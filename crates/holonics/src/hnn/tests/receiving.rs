//! The receiving phases: the grain derived from the receiver, the observability refusal (the exact
//! grain reading and its integer comparison are `receiver::face`'s, tested there); the receiving parametron's landmark tree declared from
//! the receiver and coded in the description; the active suffix address and each phase's causal
//! address; the combined read of the tree's face and the wave through `R` in the passage frame; the compare's
//! landmark steps and their deposit; and the maps' openings (the landmark tree: `R_0 = 0`, `E_0` the sign
//! generator times ½), with the deadlock they avoid. Campaign 2: the receiving letters read from the
//! clock before the cell they predict (through aeon boundaries and re-keying), restricted by whole
//! bundles, the sheet grain a scale square of the period grain, and the letters' partitions finite
//! with injective codes.

use num_bigint::BigInt;
use num_traits::{One, Zero};

use super::learning::{OPEN_BUDGET, chain, chain_declaration, moment, phases};
use super::support::{Draw, Medium, Parts, small_field};
use crate::compression::landmark::context::{
    Landmarks, Letter, LetterFamily, TreeFounding, Widths, address, letter_address,
};
use crate::hnn::HnnError;
use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Constitution, Locus};
use crate::hnn::field::{ConstitutionRead, Current, Field, FieldDeclaration, ReceiverDeclaration};
use crate::hnn::keys;
use crate::hnn::pending::PendingRatio;
use crate::hnn::port::{ExecutionPort, Handle, ReceiptDetail};
use crate::hnn::propagation::Operands;
use crate::hnn::ratio::{HolonRatio, target_phases};
use crate::hnn::receiving::{
    ActiveAddress, Feature, FeatureFamily, LetterReader, RankScope, ReceivingPhases, ReceivingRead,
    address_need, clock_letters, grain_logits, landmark_declaration, tree_code_length,
};
use crate::hnn::reference::{Reference, compose};
use crate::hnn::ring::ResonatorMaterial;
use crate::hnn::tests::support::encoded;
use crate::hnn::word::Word;
use crate::ratio::algebraic::{ExactInterval, log2_enclosure};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};
use crate::receiver::face::{GrainCell, grain_exponent};

/// `L_R = ⌈1/ε_bits⌉` (R2 M2): the chain control's tolerance of 1/16 bit (campaign 1's) gives 16,
/// and 3/40 gives 14; the first epoch is the front's hop distance, and the observability rank is
/// reported and covers `A`.
#[test]
fn the_grain_is_derived_from_the_receivers_code_tolerance() {
    let field = &chain();
    let medium = Medium::initial(field, 4);
    let current = Current::at_rest(field);
    let phases = ReceivingPhases::declare(field, &medium, &current, &field.receivers()[0]).unwrap();
    assert_eq!(phases.grain(), 16);
    assert_eq!(phases.first_epoch(), 2);
    assert_eq!(phases.epochs(), 2..4);
    assert_eq!(phases.founding(), TreeFounding::FirstArrival { depth: 2 });
    assert!(phases.rank() >= phases.aperture());
    let coarse = ReceiverDeclaration {
        ring: 2,
        aperture: 2,
        tolerance: rat(3, 40),
        founding: TreeFounding::FirstArrival { depth: 2 },
        prior: crate::compression::landmark::context::StopPrior::half(),
        mass: 1,
        base: crate::compression::landmark::context::BaseMeasure::Even,
        receiving_prior: 0,
    };
    assert_eq!(
        ReceivingPhases::declare(field, &medium, &current, &coarse)
            .unwrap()
            .grain(),
        14
    );
    let none = ReceiverDeclaration {
        tolerance: Rat::zero(),
        ..coarse
    };
    assert!(matches!(
        ReceivingPhases::declare(field, &medium, &current, &none),
        Err(HnnError::Tolerance { .. })
    ));
}

/// Review C7: an aperture beyond the receiving ring's observability rank over the word is refused,
/// and the rank is reported. A period-2 source ring injects at most 4 directions.
#[test]
fn an_aperture_beyond_the_observability_rank_is_refused() {
    let field = small_field(&[2, 3], vec![super::support::contact(0, 1, 1, 0)], 1);
    let medium = Medium::generic(&field, 7, Parts::default());
    let current = Current::at_rest(&field);
    let wide = ReceiverDeclaration {
        ring: 1,
        aperture: 5,
        tolerance: rat(1, 16),
        founding: TreeFounding::FirstArrival { depth: 2 },
        prior: crate::compression::landmark::context::StopPrior::half(),
        mass: 1,
        base: crate::compression::landmark::context::BaseMeasure::Even,
        receiving_prior: 0,
    };
    match ReceivingPhases::declare(&field, &medium, &current, &wide) {
        Err(HnnError::Observability { aperture, rank }) => {
            assert_eq!(aperture, 5);
            assert!(rank <= 4);
        }
        other => panic!("expected an observability refusal, found {other:?}"),
    }
}

/// The matched return reads the exact differential, independently checked against a linear
/// word on a non-basis source injection. This is the differential owner's linear consumer.
#[test]
fn the_anchor_differential_reads_the_linear_response() {
    let field = chain();
    let medium = Medium::initial(&field, 4);
    let current = Current::at_rest(&field);
    let phases =
        ReceivingPhases::declare(&field, &medium, &current, &field.receivers()[0]).unwrap();
    assert_eq!(phases.rank_scope(), RankScope::Linear);
    let tangent = phases.tangent_at_rest(&field, &medium, &current).unwrap();
    assert_eq!(tangent.rank().unwrap(), phases.rank());
    let mut storage: Vec<Vec<Rat>> = field
        .rings()
        .iter()
        .map(|ring| vec![Rat::zero(); ring.width()])
        .collect();
    for &ring in field.sources() {
        for (i, entry) in storage[ring].iter_mut().enumerate() {
            *entry = rat(i as i64 + 1, 3);
        }
    }
    let injection: Vec<Rat> = field
        .sources()
        .iter()
        .flat_map(|&ring| storage[ring].iter().cloned())
        .collect();
    let operands = Operands::exact_at_cut(&field, &medium, &current).unwrap();
    let mut word = Word::on_operands(&field, operands, storage).unwrap();
    let actual = word.forward(&phases).unwrap().concat();
    assert_eq!(tangent.apply(&injection).unwrap(), actual);
}

/// A quartic word refuses a global linear rank. Its declared rank is explicitly local at rest,
/// uses a producing-state differential, and retains that scope through the saved family.
#[test]
fn a_quartic_receiving_rank_is_scoped_to_its_tangent_at_rest() {
    let field = chain();
    let current = Current::at_rest(&field);
    let opening = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap();
    let width = field.ring(0).width();
    let material = ResonatorMaterial::new(
        ExactRatMatrix::identity(width)
            .unwrap()
            .scaled(&integer(16)),
        ExactRatMatrix::zero(width, width).unwrap(),
        ExactRatMatrix::zero(width, width).unwrap(),
        None,
    )
    .unwrap()
    .with_symmetric_saturation(rat(1, 65536))
    .unwrap();
    let theta = opening
        .with_ring_resonator(&field, 0, material.clone())
        .unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    assert_eq!(phases.rank_scope(), RankScope::TangentAtRest);
    assert!(matches!(
        phases.observability(&field, &theta, &current),
        Err(HnnError::Resonator { ring: 0, .. })
    ));
    let tangent = phases.tangent_at_rest(&field, &theta, &current).unwrap();
    assert_eq!(phases.rank(), tangent.rank().unwrap());
    // HessQ(0)=0: changing beta cannot change the exact tangent at zero motion, even though
    // finite nonlinear responses do change. No finite-amplitude linear certificate is inferred.
    let stronger = theta
        .clone()
        .with_ring_resonator(
            &field,
            0,
            material.with_symmetric_saturation(rat(1, 32768)).unwrap(),
        )
        .unwrap();
    assert_eq!(
        tangent,
        phases.tangent_at_rest(&field, &stronger, &current).unwrap()
    );
    let mut saved = String::new();
    phases.write_saved(&mut saved);
    assert_eq!(
        ReceivingPhases::read_saved(&field, saved.trim()).unwrap(),
        phases
    );
    assert!(
        ReceivingPhases::read_saved(
            &field,
            &saved.trim().replace("tangent-at-rest", "global-nonlinear")
        )
        .is_err()
    );
}

/// **The active suffix address and each phase's causal address** (module header of
/// `hnn::receiving`): the register shifted at every cell holds the last `D` cells newest first,
/// `Boundary` before the first; at an epoch opening at `p` with its targets known, phase `j`'s
/// address is `compression::landmark::context::address(cells, p + j, D)` exactly, so no two phases of an epoch pool
/// their lags; with no target known (a release) every phase reads the opening address.
#[test]
fn the_phase_address_is_the_trees_causal_address() {
    let mut draw = Draw::new(71);
    let cells: Vec<usize> = (0..40).map(|_| draw.below(5)).collect();
    for depth in [0usize, 1, 3, 4] {
        for aperture in [1usize, 2, 3] {
            let mut register = ActiveAddress::boundary(depth);
            let mut p = 0;
            while p + aperture <= cells.len() {
                let targets = &cells[p..p + aperture];
                for j in 0..aperture {
                    assert_eq!(
                        register.phase(targets, j).unwrap(),
                        address(&cells, p + j, depth),
                        "depth {depth}, aperture {aperture}, cell {}",
                        p + j
                    );
                    assert_eq!(register.phase(&[], j).unwrap(), address(&cells, p, depth));
                }
                for &cell in targets {
                    register.receive(cell).unwrap();
                }
                p += aperture;
            }
            assert_eq!(register.letters(), address(&cells, p, depth).as_slice());
        }
    }
    let mut register = ActiveAddress::boundary(3);
    register.receive(7).unwrap();
    assert_eq!(
        register.letters(),
        &[Letter::Cell(7), Letter::Boundary, Letter::Boundary]
    );
    assert_eq!(register.truncated(1).unwrap().letters(), &[Letter::Cell(7)]);
    assert!(register.truncated(4).is_err());
    // Three letters over 256 cells and the boundary: 9 bits each.
    assert_eq!(register.bits(256), 27);
}

/// A residual field of the chain's own rings and contacts. Its one-phase receiver lets each
/// deposit's newly founded level meet the next ingest directly; the passage and encoding stay
/// the same across founding laws.
fn residual_receiving_field() -> Field {
    let mut declared = chain_declaration(1 << 16);
    declared.receivers[0].aperture = 1;
    declared.receivers[0].founding = TreeFounding::Residual;
    Field::declare(declared.by_lattice_rule()).unwrap()
}

/// The register is the receiver's standing for the founded paths: it retains its oldest held
/// letter when a contradiction opens the next level, grows by one tick's letter, and never
/// reconstructs a letter it dropped. This checks retention/growth, not generation.
#[test]
fn the_register_grows_to_the_trees_need() {
    let field = residual_receiving_field();
    let current = Current::at_rest(&field);
    let ring = field.receivers()[0].ring;
    let mut medium = Medium::initial(&field, 4);
    let mut register = ActiveAddress::of_field(&field, &current, &medium).unwrap();
    assert_eq!(register.letters(), &[Letter::Boundary]);
    assert_eq!((register.depth(), register.need()), (1, 1));
    assert_eq!(address_need(&field, &medium), 1);
    let phases =
        ReceivingPhases::declare(&field, &medium, &current, &field.receivers()[0]).unwrap();
    assert_eq!(phases.founding(), TreeFounding::Residual);

    medium.trees[ring]
        .as_mut()
        .unwrap()
        .deposit(register.letters(), 0)
        .unwrap();
    register.meet(address_need(&field, &medium)).unwrap();
    register.receive(0).unwrap();
    assert_eq!(register.letters(), &[Letter::Cell(0)]);
    assert_eq!(register.need(), 1);

    medium.trees[ring]
        .as_mut()
        .unwrap()
        .deposit(register.letters(), 3)
        .unwrap();
    assert_eq!(address_need(&field, &medium), 2);
    register.meet(address_need(&field, &medium)).unwrap();
    assert_eq!(
        register.letters(),
        &[Letter::Cell(0)],
        "meet reads no past letter"
    );
    register.receive(3).unwrap();
    assert_eq!(register.letters(), &[Letter::Cell(3), Letter::Cell(0)]);
    assert_eq!((register.depth(), register.need()), (2, 2));
    let before = register.clone();
    assert!(matches!(
        register.meet(1),
        Err(HnnError::Shape {
            what: "an address need below the register's",
            expected: 2,
            found: 1,
        })
    ));
    assert_eq!(register, before);

    for cell in [0, 3, 2, 1, 3, 0, 1, 2, 0, 3, 1, 2] {
        let old = register.letters().to_vec();
        medium.trees[ring]
            .as_mut()
            .unwrap()
            .deposit(register.letters(), cell)
            .unwrap();
        register.meet(address_need(&field, &medium)).unwrap();
        register.receive(cell).unwrap();
        assert_eq!(register.depth(), (old.len() + 1).min(register.need()));
        assert_eq!(
            &register.letters()[1..],
            &old[..register.depth() - 1],
            "each retained letter remains at the next causal depth"
        );
        assert!(register.depth() <= register.need());
    }
    let known = [1, 2, 3];
    assert_eq!(
        register.phase(&known, 2).unwrap(),
        [
            vec![Letter::Cell(2), Letter::Cell(1)],
            register.letters().to_vec()
        ]
        .concat()
    );
    assert_eq!(
        register.phase(&known, 10).unwrap(),
        [
            vec![Letter::Cell(3), Letter::Cell(2), Letter::Cell(1)],
            register.letters().to_vec()
        ]
        .concat()
    );
    assert_eq!(
        phases.addresses(&register, &known).unwrap()[0],
        register.letters()
    );
    let cut = register.truncated(1).unwrap();
    assert_eq!(cut.need(), 1);
    assert!(
        cut.clone().meet(2).is_err(),
        "truncation is a fixed register"
    );
    assert_eq!(cut.phase(&known, 2).unwrap(), vec![Letter::Cell(2)]);

    let mut saved = String::new();
    register.write(&mut saved);
    let mut lines = saved.lines();
    let head = lines.next().unwrap();
    let mut next = |what: &'static str| lines.next().ok_or(HnnError::ContinuingState { what });
    let restored = ActiveAddress::of_field(&field, &current, &medium)
        .unwrap()
        .continued(head, &mut next)
        .unwrap();
    assert_eq!(restored, register);
    assert!(lines.next().is_none());
    let mut no_lines = |what: &'static str| Err(HnnError::ContinuingState { what });
    // Empty growing registers are refused, including when their clock text otherwise fits.
    let empty = saved.replacen(head, "address", 1);
    let mut empty_lines = empty.lines();
    let empty_head = empty_lines.next().unwrap();
    let mut next =
        |what: &'static str| empty_lines.next().ok_or(HnnError::ContinuingState { what });
    assert!(
        ActiveAddress::of_field(&field, &current, &medium)
            .unwrap()
            .continued(empty_head, &mut next)
            .is_err()
    );
    assert!(
        register
            .clone()
            .continued("address", &mut no_lines)
            .is_err()
    );

    let mut fixed = ActiveAddress::boundary(2);
    fixed.meet(2).unwrap();
    for cell in [0, 3, 1] {
        fixed.receive(cell).unwrap();
        assert_eq!((fixed.depth(), fixed.need()), (2, 2));
    }
    assert_eq!(fixed.letters(), &[Letter::Cell(1), Letter::Cell(3)]);
    assert!(fixed.meet(1).is_err());
    assert!(fixed.meet(3).is_err());
    let mut fixed_saved = String::new();
    fixed.write(&mut fixed_saved);
    assert!(fixed_saved.starts_with("address c1 c3\n"));
    let held = medium.trees[ring].take().unwrap();
    assert_eq!(
        address_need(&field, &medium),
        1,
        "the founding's opening without a tree"
    );
    medium.trees[ring] = Some(held);
}

/// A cold continuation retains the residual tree, its grown register and the arrived pending
/// ratio's whole producing register. The next actual compare/deposit/ingest agrees exactly with
/// the warm continuation; no frozen material or history is retained.
#[test]
fn a_residual_resident_saves_and_restores() {
    use crate::hnn::constitution::ContinuingState;

    let field = residual_receiving_field();
    let source = field.sources()[0];
    let ring = field.receivers()[0].ring;
    let reference = Reference::new(64, u64::MAX);
    let opening = Constitution::initial(&field, u64::MAX).unwrap();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[]))
        .unwrap();
    let phases = resident.admitted()[0].clone();
    let mut producing_address = resident.address().clone();
    for cell in [0, 3, 0] {
        producing_address = resident.address().clone();
        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let (staged, _) = reference
            .compare(&mut resident, pending, &encoded(&field, &[cell]))
            .unwrap();
        reference.deposit(&mut resident, staged).unwrap();
        let (_, ingested) = reference
            .ingest(&mut resident, Some(&moment), &encoded(&field, &[cell]))
            .unwrap();
        assert_eq!(ingested.forward.present().unwrap().cells, 1);
        assert!(!ingested.forward.present().unwrap().carry_out);
    }
    assert_eq!(resident.address().depth(), 2);
    assert_eq!(resident.address().need(), 2);
    assert_eq!(producing_address.depth(), 2);
    assert_eq!(resident.constitution().landmarks(ring).unwrap().need(), 2);

    let saved = resident.continuing_state(source).unwrap();
    let text = saved.to_text();
    assert!(text.lines().any(|line| line.starts_with("tree-residual ")));
    assert!(saved.passage().unwrap().lines().any(|line| {
        line.starts_with("phases ") && line.split_whitespace().nth(6) == Some("residual")
    }));
    let saved = ContinuingState::from_text(&text).unwrap();
    let passage = saved.resident_passage(&field, &opening).unwrap().unwrap();
    assert_eq!(&passage.parts().address, resident.address());
    let ratio = &passage.parts().arrived.as_ref().unwrap().ratio;
    assert_eq!(ratio.address(), &producing_address);
    assert_eq!(ratio.phases().founding(), TreeFounding::Residual);
    assert_eq!(
        ratio.addresses(&[1]).unwrap()[0],
        producing_address.letters()
    );
    let mut restored = reference
        .mount_continued(&field, &Current::at_rest(&field), opening, &saved)
        .unwrap();
    assert_eq!(restored.address(), resident.address());
    assert_eq!(restored.constitution(), resident.constitution());
    assert_eq!(restored.continuing_state(source).unwrap().to_text(), text);

    let next = encoded(&field, &[1]);
    let (warm_pending, warm_read) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let (cold_pending, cold_read) = reference.refine(&mut restored, &moment, &phases).unwrap();
    assert_eq!(warm_pending, cold_pending);
    assert_eq!(warm_read.forward, cold_read.forward);
    let (warm_staged, warm_compare) = reference
        .compare(&mut resident, warm_pending, &next)
        .unwrap();
    let (cold_staged, cold_compare) = reference
        .compare(&mut restored, cold_pending, &next)
        .unwrap();
    assert_eq!(warm_compare.forward, cold_compare.forward);
    assert_eq!(warm_compare.pullback, cold_compare.pullback);
    reference.deposit(&mut resident, warm_staged).unwrap();
    reference.deposit(&mut restored, cold_staged).unwrap();
    reference
        .ingest(&mut resident, Some(&moment), &next)
        .unwrap();
    reference
        .ingest(&mut restored, Some(&moment), &next)
        .unwrap();
    assert_eq!(resident.current(), restored.current());
    assert_eq!(resident.address(), restored.address());
    assert_eq!(resident.constitution(), restored.constitution());
    assert_eq!(
        resident.continuing_state(source).unwrap().to_text(),
        restored.continuing_state(source).unwrap().to_text()
    );
}

/// **The receiver declares its tree, and the field codes it** (guard 13): the tree's declaration
/// is the field's `|A|` and population, the receiver's depth and grain, the cell emitted as its odometer digits, with
/// no forced split; campaign 1 declares `D = 63`, the prior mass `2^(−3)` and the root's base, and on
/// its five classes (THE_MACHINE guard 9) at `n* = 190 = 2·5·19`, `L_R = 16`, `B = 3` the owner
/// derives the path lattice `M_p = 49` (its floor `1/(2(2³n* + 2))` at the root's base, the path
/// depth 63) and the β carrier `W = 35` (`6,148`, `8`, `50` and `37` on the bytes before October 5). A change of prior mass changes the field's code too. A change of depth changes the field's code; the initial
/// constitution carries a tree on the receiving ring only, empty, and its receiving map `R_0 = 0`
/// and source port `E_0` the declared sign sequence times ½ (entries `±½`).
#[test]
fn the_field_declares_the_tree_and_codes_it() {
    let deep = chain();
    let mut shallow = chain_declaration(1 << 20);
    shallow.receivers[0].founding = TreeFounding::FirstArrival { depth: 1 };
    let shallow = Field::declare(shallow).unwrap();
    assert_ne!(
        deep.describe(OPEN_BUDGET, 64),
        shallow.describe(OPEN_BUDGET, 64)
    );
    let campaign = Field::declare(FieldDeclaration::campaign_one(6_148)).unwrap();
    assert_eq!(
        campaign.receivers()[0].founding,
        TreeFounding::FirstArrival { depth: 63 }
    );
    assert_eq!(campaign.capacity().n_star(), 190);
    let declared = landmark_declaration(&campaign, &campaign.receivers()[0]).unwrap();
    assert_eq!(
        (
            declared.alphabet,
            declared.depth().unwrap(),
            declared.forced
        ),
        (5, 63, 0)
    );
    assert_eq!(
        (declared.population, declared.grain, declared.mass),
        (6_148, 16, 3)
    );
    let widths = Widths::derived(&declared);
    assert_eq!((widths.digits, widths.face, widths.carrier), (3, 49, 35));
    assert_eq!(
        declared.base,
        crate::compression::landmark::context::BaseMeasure::Root
    );
    let mut kt = FieldDeclaration::campaign_one(6_148);
    kt.receivers[0].mass = 1;
    assert_ne!(
        Field::declare(kt).unwrap().describe(OPEN_BUDGET, 64),
        campaign.describe(OPEN_BUDGET, 64)
    );
    let theta = Constitution::initial(&campaign, CAMPAIGN_ONE_BUDGET).unwrap();
    let tree = theta.landmarks(2).unwrap();
    assert_eq!(tree.declaration(), &declared);
    // The root base's doubled floor keeps the rule below half a grain at depth 63.
    assert!(tree.face_rule() < Rat::new(1.into(), 32.into()));
    assert_eq!((tree.nodes(), tree.passed()), (0, 0));
    assert!(theta.landmarks(0).is_none());
    let map = theta.receiving_map(2).unwrap();
    assert!(map.entries().iter().all(Zero::is_zero));
    let source = theta.source_port(0).unwrap();
    assert!(
        source
            .entries()
            .iter()
            .all(|x| *x == rat(1, 2) || *x == rat(-1, 2))
    );
    assert!(source.entries().iter().any(|x| *x == rat(1, 2)));
    assert!(source.entries().iter().any(|x| *x == rat(-1, 2)));
}

/// The read is `f_j = k(a_j)/L_R + R · v_R` (the combined face): the wave read in the passage frame
/// (the anchor as it stands, whatever the receiving ring's lift), plus the tree face's grain logits
/// at phase `j`'s address, read after the epoch's earlier targets (cell order); each class's
/// real logit read at the grain, its imaginary logit (the wave's alone) halved into turns. The
/// tree logits lie on the grain, so each cell is the wave's shifted by `k_c/L_R` exactly and keeps
/// the wave's fibre; the tree's face sums to one exactly and its grain logits alone code each class
/// within one grain of `−log₂ q(c)` (`grain_code_residual`).
#[test]
fn the_read_adds_the_trees_face_to_the_passage_frame_wave() {
    let field = &chain();
    let mut medium = Medium::encoding(field, 12);
    // A tree that received a short passage, so its face differs from address to address; the
    // epoch's two cells are not yet deposited.
    let declared = landmark_declaration(field, &field.receivers()[0]).unwrap();
    let mut tree = Landmarks::new(declared).unwrap();
    let passage = [1usize, 1, 3, 0, 1, 2, 1, 1, 3, 0, 1];
    for position in 0..9 {
        tree.receive(&address(&passage, position, 2), passage[position])
            .unwrap();
    }
    medium.trees[2] = Some(tree.clone());
    // The phases are declared at rest; the read rotates by the receiving ring's phase at its cut.
    let phases = ReceivingPhases::declare(
        field,
        &medium,
        &Current::at_rest(field),
        &field.receivers()[0],
    )
    .unwrap();
    let mut register = ActiveAddress::boundary(2);
    for &cell in &passage[..9] {
        register.receive(cell).unwrap();
    }
    let targets = [passage[9], passage[10]];
    let faces = phases.tree_faces(&medium, &register, &targets).unwrap();
    assert_eq!(faces.len(), 2);
    // Phase j reads the tree after the epoch's earlier targets (cell order).
    let mut deposited = tree.clone();
    for (j, face) in faces.iter().enumerate() {
        let here = address(&passage, 9 + j, 2);
        assert_eq!(face, &deposited.face(&here, 16).unwrap());
        deposited.deposit(&here, passage[9 + j]).unwrap();
        assert_eq!(face.probabilities.iter().sum::<Rat>(), Rat::one());
        for (class, p) in face.probabilities.iter().enumerate() {
            let code = tree_code_length(face, class).unwrap();
            let exact = log2_enclosure(&p.recip()).unwrap();
            let grain = rat(1, 16);
            assert!(code.lower < &exact.upper + &grain && exact.lower < &code.upper + &grain);
        }
    }
    assert_ne!(faces[0], faces[1], "two phases read two addresses");
    let anchor = Draw::new(13).vector(4);
    let wave_read = phases.read(field, &medium, &anchor).unwrap();
    let map = medium.receiving_map(2).unwrap();
    let wave = map.apply(&anchor).unwrap();
    assert_eq!(wave_read.logits, wave);
    let stored = grain_logits(&faces[0]);
    let read = ReceivingRead::combined(wave.clone(), &faces[0], 16).unwrap();
    let combined: Vec<Rat> = wave.iter().zip(&stored).map(|(w, k)| w + k).collect();
    assert_eq!(read.logits, combined);
    assert_eq!(read.logits.len(), 2 * field.alphabet());
    for (class, cell) in read.cells.iter().enumerate() {
        assert_eq!(
            cell.representative(16) + &cell.fibre,
            read.logits[2 * class]
        );
        let alone = GrainCell::of(&wave[2 * class], 16);
        assert_eq!(cell.fibre, alone.fibre);
        assert_eq!(
            cell.representative(16),
            alone.representative(16) + &stored[2 * class]
        );
        assert_eq!(read.phases[class], &wave[2 * class + 1] / integer(2));
    }
    assert!(phases.read(field, &medium, &anchor[..2]).is_err());
    // A tree face of another grain, or a register of another depth, is refused.
    let coarse = tree.face(&address(&passage, 9, 2), 8).unwrap();
    assert!(ReceivingRead::combined(wave, &coarse, 16).is_err());
    assert!(
        phases
            .tree_faces(&medium, &ActiveAddress::boundary(3), &targets)
            .is_err()
    );
}

/// **The compare deposits its targets into the tree on their own addresses** (the landmark tree): the
/// compare's landmark steps are one per phase, in cell order, each at its phase's causal address;
/// the constitution's deposit applies them (the tree passes `A` cells and every face at a
/// deposited address moves toward its target), and no other locus's material carries them.
#[test]
fn the_compare_deposits_its_targets_on_their_own_addresses() {
    let field = chain();
    let theta = super::learning::generic(&field, 81);
    let (current, open) = moment(&field, 82, 9);
    let phases = phases(&field, &theta, &current);
    let mut register = ActiveAddress::boundary(2);
    for cell in [2usize, 3] {
        register.receive(cell).unwrap();
    }
    let pending = PendingRatio::produce(&current, &open, &register, &phases, 0).unwrap();
    let targets = [1usize, 1];
    let (word, wave) = pending.read(&field, &theta).unwrap();
    let against = pending.against(&theta, &wave, &targets).unwrap();
    let scored = pending.scored(&theta, &against, &targets).unwrap();
    let anchors = target_phases(&field, pending.anchor(), 2, &encoded(&field, &targets)).unwrap();
    let ratio = HolonRatio::compare(against.faces, &targets, &anchors).unwrap();
    let back = word
        .pull_back(
            &ratio.covector().unwrap(),
            theta.receiving_map(2).unwrap(),
            &phases,
        )
        .unwrap();
    let (_, deposit) = compose(
        &field,
        &theta,
        &pending,
        &crate::hnn::WordOpening::Rest,
        &back,
        &targets,
        &scored.steps,
    )
    .unwrap();
    assert_eq!(deposit.receiving(), &scored.steps[..]);
    let steps = deposit.landmarks();
    assert_eq!(steps.len(), 2);
    assert_eq!(
        steps[0].address,
        vec![Letter::Cell(3), Letter::Cell(2)],
        "phase 0 reads the register"
    );
    assert_eq!(
        steps[1].address,
        vec![Letter::Cell(1), Letter::Cell(3)],
        "phase 1 reads its own lag-one cell, the epoch's first target"
    );
    assert!(steps.iter().all(|step| step.ring == 2 && step.class == 1));
    assert!(deposit.loci().contains(&Locus::ReceivingMap(2)));
    let before = theta
        .landmarks(2)
        .unwrap()
        .face(&steps[1].address, 16)
        .unwrap();
    let (next, reading) = theta.deposited(&deposit).unwrap();
    assert_eq!(reading.landmarks, 2);
    let mut received = theta.population(2).unwrap().clone();
    for step in &scored.steps {
        received.receive(&step.faces()).unwrap();
    }
    assert_eq!(
        next.population(2),
        Some(&received),
        "one step a phase, in cell order"
    );
    assert_eq!(received.cells(), 2);
    let tree = next.landmarks(2).unwrap();
    assert_eq!(tree.passed(), 2);
    let after = tree.face(&steps[1].address, 16).unwrap();
    assert!(after.probabilities[1] > before.probabilities[1]);
}

/// **With every map at zero the wave never learns** (the deadlock `R_0 = 0` alone would meet): with
/// `E = 0`, the pair port's outputs `e_ρ = 0` and `R = 0`, the source moment, the open and every
/// feature `f = v_R` (the passage frame) are zero, so `R`'s step `G = Σ γ g fᵀ` is zero and the covector
/// `Rᵀ g` reaching every upstream locus is zero: after a compare and its deposit, `R` and `E` are
/// unchanged, and the model's face is the tree's exactly.
#[test]
fn the_wave_is_inert_when_every_map_opens_at_zero() {
    let field = chain();
    let a = field.alphabet();
    let initial = Constitution::initial(&field, OPEN_BUDGET).unwrap();
    let silent = initial
        .with_ports(
            0,
            None,
            Some(ExactRatMatrix::zero(field.ring(0).width(), a).unwrap()),
            None,
        )
        .unwrap();
    let reference = Reference::campaign_one();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), silent)
        .unwrap();
    let mut draw = Draw::new(91);
    let cells: Vec<usize> = (0..12).map(|_| draw.below(a)).collect();
    let (moment_id, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &cells[..6]))
        .unwrap();
    let phases = resident.admitted()[0].clone();
    let (pending, _) = reference
        .refine(&mut resident, &moment_id, &phases)
        .unwrap();
    let (staged, compared) = reference
        .compare(&mut resident, pending, &encoded(&field, &cells[6..8]))
        .unwrap();
    let pullback = compared.pullback.present().unwrap();
    assert!(
        pullback.rings[0]
            .source
            .as_ref()
            .unwrap()
            .entries()
            .iter()
            .all(Zero::is_zero)
    );
    assert!(pullback.receiving.1.entries().iter().all(Zero::is_zero));
    let before = resident.constitution().clone();
    reference.deposit(&mut resident, staged).unwrap();
    assert_eq!(
        resident.constitution().receiving_map(2),
        before.receiving_map(2)
    );
    assert_eq!(
        resident.constitution().source_port(0),
        before.source_port(0)
    );
    // The tree learned; the wave did not.
    assert_eq!(resident.constitution().landmarks(2).unwrap().passed(), 2);
}

/// **`R` opens at zero and learns from the first deposit** (the landmark tree's declared openings): at
/// the declared initial constitution (`R_0 = 0`, `E_0` the sign sequence times ½) the first
/// compare's combined face is the tree's at the grain exactly (its code length equals the tree's
/// grain face alone's), its
/// covector reaches no upstream locus (`Rᵀ g = 0`), and its deposit moves `R`; the second compare's
/// covector reaches `E`, which its deposit moves. So the first commit at which an upstream locus
/// moves is the second.
#[test]
fn r_opens_at_zero_and_learns_from_the_first_deposit() {
    let field = super::learning::chain_two();
    let a = field.alphabet();
    let reference = Reference::campaign_one();
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let mut draw = Draw::new(92);
    let cells: Vec<usize> = (0..14).map(|_| draw.below(a)).collect();
    let (moment_id, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[]))
        .unwrap();
    let phases = resident.admitted()[0].clone();
    // The cells in order, each aeon closed at the joint clock's carry-out.
    let feed = |resident: &mut crate::hnn::Resident, cells: &[usize]| {
        let mut fed = 0;
        while fed < cells.len() {
            let (_, ingested) = reference
                .ingest(resident, Some(&moment_id), &encoded(&field, &cells[fed..]))
                .unwrap();
            let ingested = ingested.forward.into_present().unwrap();
            fed += ingested.cells;
            if ingested.carry_out {
                let family = resident.admitted().to_vec();
                reference.close_aeon(resident, &family).unwrap();
            }
        }
    };
    feed(&mut resident, &cells[..6]);
    let window = |resident: &mut crate::hnn::Resident, at: usize| {
        let (pending, _) = reference.refine(resident, &moment_id, &phases).unwrap();
        let (staged, compared) = reference
            .compare(resident, pending, &encoded(&field, &cells[at..at + 2]))
            .unwrap();
        let tree = match &compared.receipt.detail {
            ReceiptDetail::Compare { tree_grain, .. } => tree_grain.clone(),
            _ => panic!("a compare's receipt"),
        };
        let holon = compared.forward.present().unwrap().clone();
        let pullback = compared.pullback.present().unwrap().clone();
        let before = resident.constitution().clone();
        reference.deposit(resident, staged).unwrap();
        feed(resident, &cells[at..at + 2]);
        (holon, tree, pullback, before)
    };
    let (holon, tree, pullback, before) = window(&mut resident, 6);
    for (phase, tree) in holon.phases().iter().zip(&tree) {
        assert_eq!(
            &phase.code_length, tree,
            "the first combined face is the tree's at the grain"
        );
    }
    let zero = |matrix: &ExactRatMatrix| matrix.entries().iter().all(Zero::is_zero);
    assert!(zero(pullback.rings[0].source.as_ref().unwrap()));
    assert!(
        !zero(&pullback.receiving.1),
        "R's own gradient is g fᵀ, f ≠ 0"
    );
    assert!(zero(before.receiving_map(2).unwrap()));
    assert!(!zero(resident.constitution().receiving_map(2).unwrap()));
    assert_eq!(
        resident.constitution().source_port(0),
        before.source_port(0),
        "the first deposit moves no upstream locus"
    );
    let (_, _, pullback, before) = window(&mut resident, 8);
    assert!(!zero(pullback.rings[0].source.as_ref().unwrap()));
    assert_ne!(
        resident.constitution().source_port(0),
        before.source_port(0),
        "the second deposit moves E"
    );
    assert_eq!(resident.constitution().commit(), 2);
    assert!(matches!(
        reference.read(&resident).unwrap().2.first(),
        Some((Handle::Moment(_), _))
    ));
}

/// A tree face of given dyadic probabilities at the grain.
fn tree_face(
    probabilities: &[Rat],
    grain: u64,
) -> crate::compression::landmark::context::LandmarkFace {
    crate::compression::landmark::context::LandmarkFace {
        grain,
        probabilities: probabilities.to_vec(),
        exponents: probabilities
            .iter()
            .map(|p| {
                grain_exponent(
                    &p.numer().to_biguint().unwrap(),
                    &p.denom().to_biguint().unwrap(),
                    grain,
                )
                .unwrap()
            })
            .collect(),
    }
}

/// **The receiver's population weighs the tree against the combined face, cell by cell** (ruling
/// A, THE_REBUILD U1; Lean `Compression/Landmark/Context/{LocalWeighing.two_face_prior,
/// Tree.sequential_mixture}`): it opens at ½/½; phase `j` of an epoch reads the population after
/// the earlier phases' faces, so the epoch's product is `½ A + ½ B` (the tree's and the combined
/// face's likelihoods) exactly enclosed, with no chart, and a weight read before phase 0's step
/// (½/½ at phase 1) is excluded; each phase's code length encloses
/// `−log₂(w_T q_T + w_C q_C)` with `q_C` the combined face's exact class mass, and the tree's own
/// `−log₂ q_T` is returned beside it; the steps carry the families' faces of the targets in cell
/// order, and an epoch without one tree face a phase is refused.
#[test]
fn the_population_weighs_the_tree_against_the_combined_face() {
    use crate::hnn::receiving::{COMBINED, TREE, receiving_population, score};
    let grain = 16;
    let trees = [
        tree_face(&[rat(1, 2), rat(1, 4), rat(1, 8), rat(1, 8)], grain),
        tree_face(&[rat(1, 4), rat(1, 4), rat(1, 4), rat(1, 4)], grain),
    ];
    // Combined logits on the grain (no fibre), so q_C is exact in ℚ: (8, 2, 2, 4)/16 for the first
    // phase, (1, 1, 1, 2)/5 for the second.
    let logits = |exponents: [i64; 4]| -> Vec<Rat> {
        exponents
            .iter()
            .flat_map(|k| [Rat::from_integer(BigInt::from(*k)), Rat::zero()])
            .collect()
    };
    let reads = [
        ReceivingRead::of_logits(logits([3, 1, 1, 2]), grain),
        ReceivingRead::of_logits(logits([0, 0, 0, 1]), grain),
    ];
    let combined = crate::hnn::ratio::Faces::of_reads(&reads, grain).unwrap();
    let population = receiving_population();
    assert_eq!(
        population.weight(TREE).unwrap(),
        ExactInterval::point(rat(1, 2))
    );
    let targets = [1usize, 3];
    let scored = score(&population, 2, &combined, &trees, &targets).unwrap();
    let code = |p: Rat| crate::compression::landmark::context::code_length(&p).unwrap();
    // Phase 0 at ½/½: q_T = 1/4, q_C = 1/8, q = 3/16.
    assert!(scored.model[0].lower <= code(rat(3, 16)).upper);
    assert!(code(rat(3, 16)).lower <= scored.model[0].upper);
    // The tree's own code lengths: two bits each.
    assert_eq!(scored.tree, vec![code(rat(1, 4)), code(rat(1, 4))]);
    // Phase 1 at w_T = (1/4)/(1/4 + 1/8) = 2/3: q_T = 1/4, q_C = 2/5, q = 3/10. The epoch's
    // product is (A + B)/2 = (1/16 + 1/20)/2 = 9/160; a weight left at ½/½ would read
    // 3/16 · 13/40 = 39/640.
    let window = crate::hnn::reference::window_code_length(&scored.model).unwrap();
    let (ideal, stale) = (code(rat(9, 160)), code(rat(39, 640)));
    assert!(window.lower <= ideal.upper && ideal.lower <= window.upper);
    assert!(
        stale.upper < window.lower,
        "the stale weight (which codes this epoch shorter) is excluded"
    );
    assert_eq!(scored.steps.len(), 2);
    assert!(scored.steps.iter().all(|step| step.ring == 2));
    assert_eq!(scored.steps[0].tree, rat(1, 4));
    for step in &scored.steps {
        assert!(step.combined.lower > Rat::zero() && step.combined.lower <= step.combined.upper);
    }
    // The staged steps received in cell order reach the population the epoch was scored through.
    let mut received = population.clone();
    for step in &scored.steps {
        received.receive(&step.faces()).unwrap();
    }
    let weight = received.weight(COMBINED).unwrap();
    // w_C after both phases: (1/8 · 2/5)/(1/4 · 1/4 + 1/8 · 2/5) = (1/20)/(1/16 + 1/20) = 4/9.
    assert!(weight.lower <= rat(4, 9) && rat(4, 9) <= weight.upper);
    assert!(score(&population, 2, &combined, &trees[..1], &targets).is_err());
}

/// **The receiver's population weighs by the families' likelihoods, cell by cell** (THE_REBUILD
/// U1; the fixture on which the retired carried ratio and the population agreed exactly, commit
/// `19f1eb61`): on dyadic faces the tree's weight is the exact posterior
/// `L_T/(L_T + L_C)` (`1/2, 3/4, 5/8, 7/16`), the face of the received class is exact
/// (`1/2, 3/8, 5/8`) and the passage's product is `15/128 = ½ L_T + ½ L_C`, each code enclosing its
/// exact code length. At an exactly zero combined face the combined family dies: its weight is
/// exactly zero, the tree's exactly one, and the face the tree's; no positive floor.
#[test]
fn the_receivers_population_weighs_by_likelihood_cell_by_cell() {
    use crate::compression::landmark::context::code_length;
    use crate::hnn::receiving::{COMBINED, ReceivingStep, TREE, receiving_population};
    let step = |tree: Rat, combined: Rat| ReceivingStep {
        ring: 2,
        tree,
        combined: ExactInterval::point(combined),
    };
    let steps = [
        step(rat(3, 4), rat(1, 4)),
        step(rat(5, 16), rat(9, 16)),
        step(rat(7, 16), rat(15, 16)),
    ];
    let weights = [rat(1, 2), rat(3, 4), rat(5, 8), rat(7, 16)];
    let faces = [rat(1, 2), rat(3, 8), rat(5, 8)];
    let mut population = receiving_population();
    let mut product = Rat::one();
    for (t, step) in steps.iter().enumerate() {
        let w = weights[t].clone();
        assert_eq!(
            population.weight(TREE).unwrap(),
            ExactInterval::point(w.clone())
        );
        assert_eq!(
            population.weight(COMBINED).unwrap(),
            ExactInterval::point(Rat::one() - &w)
        );
        let q = &w * &step.tree + (Rat::one() - &w) * &step.combined.lower;
        assert_eq!(q, faces[t]);
        assert_eq!(
            population.face_of(&step.faces()).unwrap(),
            ExactInterval::point(q.clone())
        );
        let exact = code_length(&q).unwrap();
        let weighed = population.code_of(&step.faces()).unwrap();
        assert!(weighed.lower <= exact.lower && exact.upper <= weighed.upper);
        product *= &q;
        population.receive(&step.faces()).unwrap();
    }
    assert_eq!(
        population.weight(TREE).unwrap(),
        ExactInterval::point(weights[3].clone())
    );
    assert_eq!(product, rat(15, 128));
    let exact = code_length(&product).unwrap();
    let code = population.code().unwrap();
    assert!(code.lower <= exact.lower && exact.upper <= code.upper);
    // Death: the combined face gives the received class exactly zero.
    let dying = step(rat(1, 2), Rat::zero());
    assert_eq!(
        population.face_of(&dying.faces()).unwrap(),
        ExactInterval::point(rat(7, 32))
    );
    assert_eq!(population.receive(&dying.faces()).unwrap(), vec![COMBINED]);
    assert_eq!(
        population.weight(COMBINED).unwrap(),
        ExactInterval::point(Rat::zero())
    );
    assert_eq!(
        population.weight(TREE).unwrap(),
        ExactInterval::point(Rat::one())
    );
    assert_eq!(
        population
            .face_of(&step(rat(3, 8), rat(1, 2)).faces())
            .unwrap(),
        ExactInterval::point(rat(3, 8))
    );
}

/// **The receiving face codes within one bit of the better face, and the tree is read in cell
/// order** (Lean `Compression/Landmark/Context/Tree.sequential_mixture_bounds`, the two-family
/// population at ½/½): on the exposure's chain, over the whole cut, against the tree's executed face
/// `L_T` (the face the population weighs) and the combined face `L_C`,
/// `min(L_T, L_C) ≤ L_model ≤ min(L_T, L_C) + 1`, each half read on the enclosure endpoints that can
/// refute it, with no chart drift; the population's own code (its telescope) meets the model's
/// summed code; each family's likelihood is its summed code (the population's tree code meets the
/// exposure's tree sum, its combined code the combined sum), so its log-odds is `L_C − L_T`; and the
/// tree's code length is the count-only prequential tree's over the same cut
/// (`hnn::reference::prequential`, which encloses the faces' product once, `PassageCode`, where the
/// exposure sums its epochs' enclosures): the two enclosures meet and each is narrower than
/// `2^(−60)` bits, far below the least move one cell's face read at a different standing would
/// make, so every phase of every epoch read the tree after every earlier cell.
#[test]
fn the_receiving_face_codes_within_one_bit_of_the_better_face() {
    use super::learning::chain_two_of as chain_of;
    use crate::hnn::reference::Cut;
    let n_star = chain_of(1 << 16).capacity().n_star() as usize;
    let length = n_star + n_star % 2;
    let field = chain_of(length as u64);
    let mut draw = Draw::new(97);
    let cut = Cut {
        cells: encoded(
            &field,
            &(0..length)
                .map(|k| {
                    if draw.below(8) == 0 {
                        draw.below(2)
                    } else {
                        [0, 1, 2, 1][k % 4] % 2
                    }
                })
                .collect::<Vec<_>>(),
        ),
        held_out: std::iter::once(length - 4..length).collect(),
    };
    let exposure = Reference::new(64, OPEN_BUDGET)
        .expose(&field, &cut)
        .unwrap();
    assert!(exposure.complete, "every epoch deposited");
    let total = |pick: fn(&crate::hnn::reference::Bits) -> &ExactInterval| {
        let (a, b) = (pick(&exposure.training), pick(&exposure.held_out));
        ExactInterval::new(&a.lower + &b.lower, &a.upper + &b.upper).unwrap()
    };
    let model = total(|bits| &bits.model);
    let tree = total(|bits| &bits.tree);
    let combined = total(|bits| &bits.combined);
    let lowest = |a: &Rat, b: &Rat| if a < b { a.clone() } else { b.clone() };
    // L_model ≤ min(L_T, L_C) + 1, refuted only if the lower endpoint passes the upper ones.
    assert!(model.lower <= lowest(&tree.upper, &combined.upper) + integer(1));
    // min(L_T, L_C) ≤ L_model, refuted only if the upper endpoint falls below the lower ones.
    assert!(lowest(&tree.lower, &combined.lower) <= model.upper);
    let meet = |a: &ExactInterval, b: &ExactInterval| a.lower <= b.upper && b.lower <= a.upper;
    let report = exposure.population.as_ref().unwrap();
    assert!(
        meet(&report.code, &model),
        "the telescope is the summed code"
    );
    assert!(meet(report.tree.as_ref().unwrap(), &tree));
    assert!(meet(report.combined.as_ref().unwrap(), &combined));
    let odds = report.odds.as_ref().unwrap();
    assert!(odds.lower <= &combined.upper - &tree.lower);
    assert!(&combined.lower - &tree.upper <= odds.upper);
    assert_eq!(
        report.cells,
        exposure.training.cells + exposure.held_out.cells
    );
    // The tree read in cell order is the count-only prequential tree, exactly.
    let receiver = &field.receivers()[0];
    let declared = landmark_declaration(&field, receiver).unwrap();
    let letters = crate::compression::landmark::context::cell_letters(
        &cut.cells.classes_read().collect::<Vec<_>>(),
    );
    let alone = crate::hnn::reference::prequential(&cut, &letters, &declared).unwrap();
    let narrow = Rat::new(1.into(), num_bigint::BigInt::from(1u8) << 60usize);
    for (exposed, measured) in [
        (&exposure.training.tree, &alone.development.tree),
        (&exposure.held_out.tree, &alone.held_out.tree),
    ] {
        assert!(exposed.lower <= measured.upper && measured.lower <= exposed.upper);
        assert!(&exposed.upper - &exposed.lower < narrow);
        assert!(&measured.upper - &measured.lower < narrow);
    }
    assert_eq!(
        (exposure.training.cells, exposure.held_out.cells),
        (alone.development.cells, alone.held_out.cells)
    );
}

// -------------------------------------------------------------------------------------------
// campaign 2: the receiving letters

/// Campaign 1's field (four closing rings of periods 5, 7, 11, 13) over a declared population.
fn campaign_field() -> Field {
    Field::declare(FieldDeclaration::campaign_one(6_148)).unwrap()
}

/// Rings 0 and 1's phase classes at their declared periods.
fn clock_family() -> FeatureFamily {
    FeatureFamily::new(vec![
        Feature::Phase { ring: 0, grain: 5 },
        Feature::Phase { ring: 1, grain: 7 },
    ])
    .unwrap()
}

/// **The bundle letters are read from the clock before the cell they predict** (Lean
/// `Compression/Landmark/Context/Address.{bundle_causal, address_descends_retention}`): over a passage long enough
/// for the joint clock's carry-outs and their re-keyings, a register that receives each cell (its
/// clock stepping as the lift point does, synchronized after each re-keying) holds
/// `letter_address` of the replayed clock letters at every epoch, and each phase's address, read
/// by a copy of the register's clock over the epoch's earlier targets, is the letter address at
/// `p + j`. Changing every cell from `j` on changes no letter of the address at `j`: no bundle reads
/// the cell it predicts. The register's clock agrees with the lift point throughout.
#[test]
fn the_bundle_letters_are_read_from_the_clock_before_the_cell_they_predict() {
    let field = campaign_field();
    let family = clock_family();
    let mut draw = Draw::new(29);
    let cells: Vec<usize> = (0..3_000)
        .map(|_| (draw.next() % super::support::classes(&field) as u64) as usize)
        .collect();
    let letters = clock_letters(&field, &family, &encoded(&field, &cells), &[]).unwrap();
    assert!(matches!(letters[0], Letter::Bundle(_)));
    let depth = 3;
    let aperture = 2;
    let mut current = Current::at_rest(&field);
    let mut register = ActiveAddress::of_reader(
        depth,
        LetterReader::of(&field, family.clone(), &current).unwrap(),
    );
    let (mut aeon_start, mut rekeyed) = (0usize, 0usize);
    let crib = field.crib();
    let mut p = 0;
    while p + aperture <= cells.len() {
        assert_eq!(
            register.letters(),
            letter_address(&letters, p, depth).as_slice()
        );
        let targets = &cells[p..p + aperture];
        for j in 0..aperture {
            assert_eq!(
                register.phase(targets, j).unwrap(),
                letter_address(&letters, p + j, depth),
                "cell {}",
                p + j
            );
        }
        for (offset, &cell) in targets.iter().enumerate() {
            let step = current.step(&field, &encoded(&field, &[cell]), 0).unwrap();
            register.receive(cell).unwrap();
            assert!(register.reader().agrees(&field, &current, current.lift()));
            if step.carry_out {
                let end = p + offset + 1;
                let from = end.saturating_sub(crib.window).max(aeon_start);
                let location = keys::locate_closing(
                    &field,
                    &current,
                    &encoded(&field, &cells[from..end]),
                    crib.offset,
                )
                .unwrap();
                location.rekey(&field, &mut current).unwrap();
                register.synchronize(&field, &current).unwrap();
                aeon_start = end;
                rekeyed += 1;
            }
        }
        p += aperture;
    }
    assert!(rekeyed >= 1, "the passage crossed an aeon boundary");
    for j in [1usize, 17, 400, 1_500, 2_999] {
        let mut changed = cells.clone();
        for cell in &mut changed[j..] {
            *cell = super::support::classes(&field) - 1 - *cell;
        }
        let again = clock_letters(&field, &family, &encoded(&field, &changed), &[]).unwrap();
        assert_eq!(
            letter_address(&again, j, depth),
            letter_address(&letters, j, depth),
            "the address at {j} reads no cell from {j} on"
        );
    }
}

/// **The address restricts by whole bundles, and the sheet grain is a scale square** (Lean
/// `Compression/Landmark/Context/Address.{bundle_restrict, feature_scale_square}`): restricting the address at `D`
/// to `d` bundles is the address at `d`, and the bundle tree's letters of the restricted address
/// are the first `d(1 + r)` letters of the full one's; the half-turn sheet letters (grain 2) are the
/// coarsening `k ↦ ⌊2k/d_g⌋` of the period-grain letters, tick by tick, so coarsening commutes
/// with the restriction.
#[test]
fn the_address_restricts_by_whole_bundles_and_the_sheets_are_a_scale_square() {
    let field = campaign_field();
    let family = clock_family();
    let sheets = FeatureFamily::new(vec![
        Feature::Phase { ring: 0, grain: 2 },
        Feature::Phase { ring: 1, grain: 2 },
    ])
    .unwrap();
    let mut draw = Draw::new(41);
    let cells: Vec<usize> = (0..1_500)
        .map(|_| (draw.next() % super::support::classes(&field) as u64) as usize)
        .collect();
    let letters = clock_letters(&field, &family, &encoded(&field, &cells), &[]).unwrap();
    let coarse = clock_letters(&field, &sheets, &encoded(&field, &cells), &[]).unwrap();
    let declared =
        |family: LetterFamily| crate::compression::landmark::context::LandmarkDeclaration {
            alphabet: 256,
            founding: TreeFounding::FirstArrival { depth: 4 },
            forced: 0,
            population: 6_148,
            grain: 16,
            family,
            prior: crate::compression::landmark::context::StopPrior::half(),
            capacity: crate::compression::landmark::context::Capacity::Unbounded,
            mass: 1,
            base: crate::compression::landmark::context::BaseMeasure::Even,
        };
    let tree = Landmarks::new(declared(family.letters().clone())).unwrap();
    let coarsen = |letter: Letter| match letter {
        Letter::Bundle(bundle) => {
            let values = family.letters().decode(bundle.features);
            Letter::Bundle(crate::compression::landmark::context::Bundle {
                cell: bundle.cell,
                features: sheets
                    .letters()
                    .encode(&[(2 * values[0]) / 5, (2 * values[1]) / 7])
                    .unwrap(),
            })
        }
        other => other,
    };
    for position in [0usize, 1, 5, 333, 1_499] {
        let full = letter_address(&letters, position, 4);
        for d in 0..=4 {
            assert_eq!(full[..d], letter_address(&letters, position, d)[..]);
            let restricted = [full[..d].to_vec(), vec![Letter::Boundary; 4 - d]].concat();
            let flat = tree.arena().letters(&full);
            let cut = tree.arena().letters(&restricted);
            assert_eq!(flat[0][..d], cut[0][..d]);
            assert_eq!(flat[1][..3 * d], cut[1][..3 * d]);
        }
        let coarse_address = letter_address(&coarse, position, 4);
        let mapped: Vec<Letter> = full.iter().map(|&letter| coarsen(letter)).collect();
        assert_eq!(mapped, coarse_address);
        for d in 0..=4 {
            let restricted: Vec<Letter> = full[..d].iter().map(|&l| coarsen(l)).collect();
            assert_eq!(restricted, letter_address(&coarse, position, d));
        }
    }
}

/// **The letters' partitions are finite and their codes injective** (Lean
/// `Compression/Landmark/Context/Address.{phase_partition_finite, lock_partition_finite, bundle_code_injective}`):
/// a ring's phases `k/d` read at grain `g ≤ d` fall in `[0, g)`, cover it, and each fibre is below
/// `1/g`; the lock letters at `(P, Q)` are `Unlocked` and the reduced `(p, q)`, `1 ≤ p ≤ P`,
/// `1 ≤ q ≤ Q` (the contact owner's family, `hnn::contact::ContactLock::code`), coded onto
/// `[0, 1 + #box)` one to one, an address outside the family refused; the contact slot's value
/// `lock · 5 + kind` is one to one onto its size; the features' mixed-radix code round-trips and is
/// one to one; and the bundle code `1 + x + |A| f` is one to one with the boundary at 0.
#[test]
fn the_letter_partitions_are_finite_and_their_codes_injective() {
    use crate::compression::landmark::context::Bundle;
    use crate::hnn::contact::{ContactLock, ContactReading, LockDeclaration};
    use crate::navigator::trace::SiteKind;
    use num_bigint::BigUint;
    use std::collections::BTreeSet;
    for period in [5u64, 7, 11, 13] {
        for grain in [2u64, period] {
            let classes: BTreeSet<u64> = (0..period)
                .map(|k| {
                    let cell = GrainCell::of(&rat(k as i64, period as i64), grain);
                    assert!(cell.fibre < rat(1, grain as i64));
                    assert_eq!(cell.carry, BigInt::zero());
                    cell.phase
                })
                .collect();
            assert_eq!(classes, (0..grain).collect::<BTreeSet<u64>>());
        }
    }
    let gcd = |mut a: u64, mut b: u64| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let bound = |p: u64, q: u64| LockDeclaration {
        numerator: BigUint::from(p),
        denominator: BigUint::from(q),
    };
    let locked = |p: u64, q: u64| ContactLock::Locked {
        numerator: BigUint::from(p),
        denominator: BigUint::from(q),
    };
    for p_bound in [0u64, 1, 4, 9, 30] {
        for q_bound in [0u64, 1, 3, 9, 13] {
            let at = bound(p_bound, q_bound);
            let reduced = (1..=q_bound)
                .flat_map(|q| (1..=p_bound).map(move |p| (p, q)))
                .filter(|&(p, q)| gcd(p, q) == 1)
                .count() as u64;
            assert_eq!(at.letters().unwrap(), 1 + reduced);
            let mut codes = BTreeSet::from([ContactLock::Unlocked.code(&at).unwrap()]);
            for q in 0..=q_bound + 1 {
                for p in 0..=p_bound + 1 {
                    let inside = p >= 1 && q >= 1 && p <= p_bound && q <= q_bound;
                    match locked(p, q).code(&at) {
                        Ok(code) => {
                            assert!(inside && gcd(p, q) == 1, "({p}, {q})");
                            assert!(codes.insert(code));
                        }
                        Err(_) => assert!(!inside || gcd(p, q) != 1, "({p}, {q})"),
                    }
                }
            }
            assert_eq!(codes, (0..at.letters().unwrap()).collect());
        }
    }
    // Campaign 1's derived bounds, the horizon: contact 0 → 1 reads rates above one (P = 1001,
    // Q = 143).
    let field = campaign_field();
    let derived = LockDeclaration::derived(&field, 0);
    assert_eq!(derived.numerator, BigUint::from(7u32 * 11 * 13));
    assert_eq!(derived.denominator, BigUint::from(11u32 * 13));
    assert!(locked(8, 5).code(&derived).is_ok());
    let at = bound(3, 3);
    let slot = Feature::Contact {
        contact: 0,
        bound: at.clone(),
    };
    let kinds = [
        SiteKind::Rotation,
        SiteKind::Null,
        SiteKind::Boost,
        SiteKind::Reflection,
        SiteKind::Degenerate,
    ];
    let mut values = BTreeSet::new();
    let locks = (1..=3u64)
        .flat_map(|q| (1..=3u64).map(move |p| (p, q)))
        .filter(|&(p, q)| gcd(p, q) == 1)
        .map(|(p, q)| locked(p, q))
        .chain([ContactLock::Unlocked]);
    for lock in locks {
        for kind in kinds {
            let reading = ContactReading {
                contact: 0,
                lock: lock.clone(),
                kind,
            };
            assert!(values.insert(slot.contact_value(&reading).unwrap()));
        }
    }
    assert_eq!(values, (0..slot.size().unwrap()).collect());
    let declared = FeatureFamily::new(vec![
        Feature::Phase { ring: 0, grain: 3 },
        slot.clone(),
        Feature::Phase { ring: 1, grain: 2 },
    ])
    .unwrap();
    let family = declared.letters();
    assert_eq!(family.codes(), 3 * at.letters().unwrap() * 5 * 2);
    let mut codes = BTreeSet::new();
    let mut bundles = BTreeSet::from([family.bundle_code(Letter::Boundary, 4)]);
    for a in 0..3 {
        for b in 0..slot.size().unwrap() {
            for c in 0..2 {
                let code = family.encode(&[a, b, c]).unwrap();
                assert_eq!(family.decode(code), vec![a, b, c]);
                assert!(codes.insert(code));
                for cell in 0..4 {
                    let letter = Letter::Bundle(Bundle {
                        cell,
                        features: code,
                    });
                    assert!(bundles.insert(family.bundle_code(letter, 4)));
                }
            }
        }
    }
    assert_eq!(u64::from(*codes.iter().max().unwrap()) + 1, family.codes());
    assert_eq!(bundles.len() as u64, family.bundle_codes(4));
    assert!(family.encode(&[3, 0, 0]).is_err());
    assert!(
        FeatureFamily::new(vec![Feature::Phase {
            ring: 0,
            grain: 1 << 33
        }])
        .is_err()
    );
    // A slot of one letter carries nothing: no family declares one, and the constant-slot control
    // is its own constructor, never a declared family.
    assert!(FeatureFamily::new(vec![Feature::Phase { ring: 0, grain: 1 }]).is_err());
    let control = LetterFamily::constant_control(2);
    assert_eq!(control.sizes(), &[1, 1]);
    assert_eq!(control.codes(), 1);
}

/// **The contact letters are the contact owner's readings, read from the register's retained state
/// before the cell they predict** (campaign 2; Lean `Compression/Landmark/Context/Address.bundle_causal`,
/// `HNN/Contact.contact_lock_address`). Over a passage through carry-outs and re-keyings, with the
/// register refreshed from a constitution after each epoch's ingest (the site kinds changing where
/// a boost is declared on contact 0 for a stretch of epochs):
/// - each tick's contact letters are `hnn::contact::contact_readings` of the lift point after the
///   tick, from the aeon's opening, at the constitution of the last refresh (`ContactReading::letter`);
/// - each phase's address, read at the epoch's cut by a copy of the register (as a pending ratio
///   copies it), is the address the register's own letters give at `p + j`: the compare and the
///   ingest read the same letters, since no refresh falls inside an epoch;
/// - the register's clock agrees with the lift point, windings since the opening included;
/// - the replay `clock_letters` with the kinds held at each tick gives the register's letters, and
///   changing every cell from `j` on changes no letter of the address at `j`.
#[test]
fn the_contact_letters_are_read_from_the_register_before_the_cell_they_predict() {
    use crate::hnn::contact::{LockDeclaration, contact_readings, site_kinds};
    use crate::navigator::trace::SiteKind;
    let field = campaign_field();
    let theta = Constitution::initial(&field, OPEN_BUDGET).unwrap();
    let width = field.contact(0).width();
    let boosted = theta
        .clone()
        .with_contact_signature(&field, 0, (0..width).map(|j| j != 0).collect())
        .unwrap();
    assert_eq!(site_kinds(&field, &boosted).unwrap()[0], SiteKind::Boost);
    let family = FeatureFamily::new(vec![
        Feature::contact(&field, 1),
        Feature::contact(&field, 0),
    ])
    .unwrap();
    let bounds: Vec<(usize, LockDeclaration)> = family
        .features()
        .iter()
        .map(|feature| match feature {
            Feature::Contact { contact, bound } => (*contact, bound.clone()),
            Feature::Phase { .. } => unreachable!("a contact family"),
        })
        .collect();
    let mut draw = Draw::new(53);
    let cells: Vec<usize> = (0..3_000)
        .map(|_| (draw.next() % super::support::classes(&field) as u64) as usize)
        .collect();
    let (depth, aperture) = (3, 2);
    let mut current = Current::at_rest(&field);
    let mut opening = current.clone();
    let mut reader = LetterReader::of(&field, family.clone(), &current).unwrap();
    assert!(
        reader.clone().tick(cells[0]).is_err(),
        "a contact letter reads the kinds of a refresh"
    );
    reader.refresh(&field, &theta).unwrap();
    let mut register = ActiveAddress::of_reader(depth, reader);
    let (mut received, mut held, mut predicted) = (Vec::new(), Vec::new(), Vec::new());
    let (mut aeon_start, mut rekeyed, mut locked) = (0usize, 0usize, 0usize);
    let crib = field.crib();
    let mut p = 0;
    while p + aperture <= cells.len() {
        let window = p / aperture;
        // Published after this epoch's ingest; the epoch's ticks hold the previous epoch's.
        let published = if (300..700).contains(&window) {
            &boosted
        } else {
            &theta
        };
        let holding = if (301..701).contains(&window) {
            &boosted
        } else {
            &theta
        };
        let targets = &cells[p..p + aperture];
        let cut = register.clone();
        for j in 0..aperture {
            predicted.push((p + j, cut.phase(targets, j).unwrap()));
        }
        for &cell in targets {
            let step = current.step(&field, &encoded(&field, &[cell]), 0).unwrap();
            register.receive(cell).unwrap();
            let letter = register.letters()[0];
            received.push(letter);
            held.push(site_kinds(&field, holding).unwrap());
            let readings = contact_readings(&field, holding, &current, Some(&opening)).unwrap();
            let Letter::Bundle(bundle) = letter else {
                panic!("a bundle letter")
            };
            let values = family.letters().decode(bundle.features);
            for ((contact, bound), value) in bounds.iter().zip(&values) {
                assert_eq!(*value, readings[*contact].letter(bound).unwrap());
                if readings[*contact].lock != crate::hnn::contact::ContactLock::Unlocked {
                    locked += 1;
                }
            }
            let carry = if step.carry_out {
                current.lift().to_vec()
            } else {
                opening.lift().to_vec()
            };
            assert!(register.reader().agrees(&field, &current, &carry));
            if step.carry_out {
                let end = received.len();
                let from = end.saturating_sub(crib.window).max(aeon_start);
                let location = keys::locate_closing(
                    &field,
                    &current,
                    &encoded(&field, &cells[from..end]),
                    crib.offset,
                )
                .unwrap();
                location.rekey(&field, &mut current).unwrap();
                register.synchronize(&field, &current).unwrap();
                opening = current.clone();
                aeon_start = end;
                rekeyed += 1;
            }
        }
        // The resident refreshes after the epoch's ingest, from the constitution then published.
        register.refresh(&field, published).unwrap();
        p += aperture;
    }
    assert!(rekeyed >= 1, "the passage crossed an aeon boundary");
    assert!(locked > 0, "some contact locked within an aeon");
    for (position, address) in &predicted {
        assert_eq!(
            address,
            &letter_address(&received, *position, depth),
            "cell {position}"
        );
    }
    let replayed = clock_letters(
        &field,
        &family,
        &encoded(&field, &cells[..received.len()]),
        &held,
    )
    .unwrap();
    assert_eq!(replayed, received);
    for j in [1usize, 17, 400, 1_500, 2_999] {
        let mut changed = cells[..received.len()].to_vec();
        for cell in &mut changed[j..] {
            *cell = super::support::classes(&field) - 1 - *cell;
        }
        let again = clock_letters(&field, &family, &encoded(&field, &changed), &held).unwrap();
        assert_eq!(
            letter_address(&again, j, depth),
            letter_address(&received, j, depth),
            "the address at {j} reads no cell from {j} on"
        );
    }
}

/// The receiver's spans of cells are the epochs of the cell clock at the receiver's section (U5;
/// Lean `Aeon/Clock/Epoch.{forward_epoch_is_window, mem_epoch_digitTicks, odometer_tower}`): for
/// every aperture `A` and passage of `n` cells, the epochs tile the passage as
/// `[kA, min((k + 1)A, n))`, cell `c` is read in its epoch `⌊c/A⌋`, the epochs that close number
/// the section's flux `⌊n/A⌋`, and the cell clock's own grain coarsens to the receiver's by the
/// carry `winding A`. The declared receiver reads its epochs through the same law, and `A = 0` is
/// no section.
#[test]
fn the_receiving_windows_are_the_epochs_of_the_cell_clock() {
    use crate::aeon::{ClockLift, EpochTower, epochs};
    use crate::geometry::winding::winding;
    use crate::hnn::receiving::receiving_windows;
    use num_bigint::BigUint;
    for aperture in 1usize..=4 {
        for n in 0usize..=13 {
            let windows = receiving_windows(n, aperture).unwrap();
            let expected: Vec<_> = (0..n.div_ceil(aperture))
                .map(|k| k * aperture..((k + 1) * aperture).min(n))
                .collect();
            assert_eq!(windows, expected, "A = {aperture}, n = {n}");
            for (k, window) in windows.iter().enumerate() {
                assert!(window.clone().all(|cell| cell / aperture == k));
            }
            let closed = windows.iter().filter(|w| w.len() == aperture).count();
            assert_eq!(closed, n / aperture);
            // The tower: the cell clock's own grain one, then the receiver's grain A.
            let lift = ClockLift::new(vec![BigUint::one()]).unwrap();
            let aeon = lift
                .forward(vec![BigInt::zero()], &[BigInt::from(n)])
                .unwrap();
            let at =
                |grain: usize| epochs(&aeon, lift.ring_section(0, BigUint::from(grain)).unwrap());
            let receiver = at(aperture);
            assert_eq!(receiver.flux(), BigInt::from(n / aperture));
            let tower = EpochTower::new(vec![at(1), receiver]).unwrap();
            for (fine, coarse) in tower.coarsen(0, 1).unwrap() {
                assert_eq!(
                    BigUint::from(coarse),
                    winding(&BigUint::from(aperture), &BigUint::from(fine)).unwrap()
                );
            }
        }
    }
    assert!(receiving_windows(5, 0).is_err());
    let field = &chain();
    let medium = Medium::initial(field, 4);
    let current = Current::at_rest(field);
    let phases = ReceivingPhases::declare(field, &medium, &current, &field.receivers()[0]).unwrap();
    assert_eq!(
        phases.windows(7).unwrap(),
        receiving_windows(7, phases.aperture()).unwrap()
    );
}

// The held reader is a producing operand, not a value recomputed from today's material.
#[test]
fn saved_contact_address_preserves_the_producing_site_kinds() {
    use crate::hnn::receiving::{ActiveAddress, Feature, FeatureFamily, LetterReader};
    use crate::navigator::trace::SiteKind;
    let field = chain();
    let current = crate::hnn::Current::at_rest(&field);
    let family = FeatureFamily::new(vec![Feature::contact(&field, 0)]).unwrap();
    let depth = field.receivers()[0].founding.opening();
    let mut reader = LetterReader::of(&field, family.clone(), &current).unwrap();
    reader
        .hold_kinds(vec![SiteKind::Rotation; field.contacts().len()])
        .unwrap();
    let original = ActiveAddress::of_reader(depth, reader);
    let mut today = LetterReader::of(&field, family, &current).unwrap();
    today
        .hold_kinds(vec![SiteKind::Boost; field.contacts().len()])
        .unwrap();
    let prototype = ActiveAddress::of_reader(depth, today);
    assert_ne!(
        original.phase(&[0], 1).unwrap(),
        prototype.phase(&[0], 1).unwrap(),
        "the fixture must actually separate producing and contemporary letters"
    );
    let mut text = String::new();
    original.write(&mut text);
    let mut lines = text.lines();
    let head = lines.next().unwrap();
    let mut next = |what: &'static str| {
        lines
            .next()
            .ok_or(crate::hnn::HnnError::ContinuingState { what })
    };
    let restored = prototype.continued(head, &mut next).unwrap();
    assert_eq!(restored, original);
    assert_eq!(
        restored.phase(&[0], 1).unwrap(),
        original.phase(&[0], 1).unwrap()
    );
    assert!(lines.next().is_none());
}

// Recompute the outer checksum normally: refusal must come from the missing passage operands,
// not from deliberately corrupting ContinuingState's checksum.
#[test]
fn cold_restore_refuses_unversioned_or_unknown_passages() {
    use crate::hnn::constitution::ContinuingState;
    use crate::hnn::reference::Reference;
    let field = chain();
    let reference = Reference::new(64, u64::MAX);
    let current = crate::hnn::Current::at_rest(&field);
    let source = field.sources()[0];
    for payload in ["lift 0 0 0\n", "resident-passage 5\n"] {
        let opening = crate::hnn::Constitution::initial(&field, u64::MAX).unwrap();
        let state = opening
            .continuing_state(source)
            .unwrap()
            .with_passage(Some(payload.to_string()));
        let checked = ContinuingState::from_text(&state.to_text()).unwrap();
        assert!(matches!(
            reference.mount_continued(&field, &current, opening, &checked),
            Err(crate::hnn::HnnError::ContinuingState { .. })
        ));
    }
}

// Change an inner passage operand, then regenerate and verify the real outer checksum.
// These fixtures must reach the native passage/moment reader, not fail checksum validation.
fn cold_v3_changed_line(
    state: &crate::hnn::constitution::ContinuingState,
    prefix: &str,
    replacement: &str,
) -> crate::hnn::constitution::ContinuingState {
    let mut changed = 0usize;
    let lines: Vec<String> = state
        .passage()
        .unwrap()
        .lines()
        .map(|line| {
            if line.starts_with(prefix) {
                changed += 1;
                replacement.to_string()
            } else {
                line.to_string()
            }
        })
        .collect();
    assert_eq!(
        changed, 1,
        "the fixture must change exactly its intended operand"
    );
    let changed = state.clone().with_passage(Some(lines.join("\n") + "\n"));
    crate::hnn::constitution::ContinuingState::from_text(&changed.to_text()).unwrap()
}

fn cold_v3_initial_state(
    field: &crate::hnn::Field,
) -> (
    crate::hnn::reference::Reference,
    crate::hnn::port::MomentId,
    crate::hnn::constitution::ContinuingState,
) {
    use crate::hnn::port::ExecutionPort;
    let reference = crate::hnn::reference::Reference::new(64, u64::MAX);
    let mut resident = reference
        .mount(field, &crate::hnn::Current::at_rest(field))
        .unwrap();
    let (moment, ingested) = reference
        .ingest(&mut resident, None, &encoded(&field, &[0]))
        .unwrap();
    assert!(!ingested.forward.present().unwrap().carry_out);
    let state = resident.continuing_state(field.sources()[0]).unwrap();
    (reference, moment, state)
}

#[test]
fn cold_restore_refuses_a_checksummed_exhausted_handle_counter() {
    let field = chain();
    let (reference, _, state) = cold_v3_initial_state(&field);
    let invalid = cold_v3_changed_line(
        &state,
        "handle-counter ",
        &format!("handle-counter {}", u64::MAX),
    );
    assert!(matches!(
        reference.mount_continued(
            &field,
            &crate::hnn::Current::at_rest(&field),
            crate::hnn::Constitution::initial(&field, u64::MAX).unwrap(),
            &invalid,
        ),
        Err(crate::hnn::HnnError::ContinuingState {
            what: "an exhausted resident handle counter",
        })
    ));
}

#[test]
fn cold_restore_refuses_a_checksummed_cursor_at_nonempty_window_end() {
    let field = chain();
    let (reference, _, state) = cold_v3_initial_state(&field);
    let reach = field.offsets().iter().copied().max().unwrap_or(0);
    assert!(reach > 0);
    let head = state
        .passage()
        .unwrap()
        .lines()
        .find(|line| line.starts_with("moment "))
        .unwrap();
    let mut words: Vec<String> = head.split_whitespace().map(str::to_string).collect();
    assert_eq!(words.len(), 5);
    words[2] = reach.to_string();
    let invalid = cold_v3_changed_line(&state, "moment ", &words.join(" "));
    assert!(matches!(
        reference.mount_continued(
            &field,
            &crate::hnn::Current::at_rest(&field),
            crate::hnn::Constitution::initial(&field, u64::MAX).unwrap(),
            &invalid,
        ),
        Err(crate::hnn::HnnError::ContinuingState {
            what: "the moment against the field's declaration",
        })
    ));
}

#[test]
fn cold_restore_preserves_empty_window_zero_cursor_and_rejects_nonzero() {
    use crate::hnn::port::ExecutionPort;
    let field = super::learning::chain_of(1 << 16);
    assert!(field.offsets().is_empty());
    let (reference, moment, state) = cold_v3_initial_state(&field);
    assert!(
        state
            .passage()
            .unwrap()
            .lines()
            .any(|line| line == "window")
    );
    let checked = crate::hnn::constitution::ContinuingState::from_text(&state.to_text()).unwrap();
    let mut restored = reference
        .mount_continued(
            &field,
            &crate::hnn::Current::at_rest(&field),
            crate::hnn::Constitution::initial(&field, u64::MAX).unwrap(),
            &checked,
        )
        .unwrap();
    assert_eq!(
        restored.continuing_state(field.sources()[0]).unwrap(),
        checked
    );
    let (_, ingested) = reference
        .ingest(&mut restored, Some(&moment), &encoded(&field, &[0]))
        .unwrap();
    assert_eq!(
        ingested.forward.present().unwrap().cells,
        1,
        "the valid empty-window state must execute its actual ingest consumer"
    );
    let head = state
        .passage()
        .unwrap()
        .lines()
        .find(|line| line.starts_with("moment "))
        .unwrap();
    let mut words: Vec<String> = head.split_whitespace().map(str::to_string).collect();
    assert_eq!(words[2], "0");
    words[2] = "1".to_string();
    let invalid = cold_v3_changed_line(&state, "moment ", &words.join(" "));
    assert!(matches!(
        reference.mount_continued(
            &field,
            &crate::hnn::Current::at_rest(&field),
            crate::hnn::Constitution::initial(&field, u64::MAX).unwrap(),
            &invalid,
        ),
        Err(crate::hnn::HnnError::ContinuingState {
            what: "the moment against the field's declaration",
        })
    ));
}

#[test]
fn cold_restore_handle_exhaustion_is_typed_before_new_ingest_work() {
    use crate::hnn::port::ExecutionPort;
    let field = chain();
    let (reference, _, state) = cold_v3_initial_state(&field);
    let near_end = cold_v3_changed_line(
        &state,
        "handle-counter ",
        &format!("handle-counter {}", u64::MAX - 1),
    );
    let mut restored = reference
        .mount_continued(
            &field,
            &crate::hnn::Current::at_rest(&field),
            crate::hnn::Constitution::initial(&field, u64::MAX).unwrap(),
            &near_end,
        )
        .unwrap();
    // Allocate the last identifier without advancing the clock, so the next call is
    // admitted to ingest and cannot be intercepted by the carry-out boundary.
    let (last, _) = reference
        .ingest(&mut restored, None, &encoded(&field, &[]))
        .unwrap();
    assert_eq!(last.0, u64::MAX);
    let (_, before_current, before_handles) = reference.read(&restored).unwrap();
    let before_address = restored.address().clone();
    let before_material = restored.constitution().clone();
    let before_balance = restored.ledger().balance().clone();
    assert!(matches!(
        reference.ingest(&mut restored, None, &encoded(&field, &[0])),
        Err(crate::hnn::HnnError::HandleCounterExhausted)
    ));
    let (_, after_current, after_handles) = reference.read(&restored).unwrap();
    assert_eq!(after_current, before_current);
    assert_eq!(after_handles, before_handles);
    assert_eq!(restored.address(), &before_address);
    assert_eq!(restored.constitution(), &before_material);
    assert_eq!(restored.ledger().balance(), &before_balance);
}

/// **The field declares its receivers' letter family** (`Field::with_letter_family`; the
/// online-learning record §7): a field declares the cell-only family unless it says otherwise, and
/// `letter_family` reads the field's declaration; a phase slot on ring 0 at a grain dividing its
/// period is admitted and read back; a phase slot on a ring the field does not have, or at a grain
/// that does not divide the ring's period, and a contact slot past the field's contacts are refused.
#[test]
fn the_field_declares_its_receivers_letter_family() {
    use crate::hnn::receiving::{Feature, FeatureFamily, letter_family};
    let field = campaign_field();
    assert_eq!(letter_family(&field), FeatureFamily::cells());
    let period = field.ring(0).period();
    let phase = FeatureFamily::new(vec![Feature::Phase {
        ring: 0,
        grain: period,
    }])
    .unwrap();
    let declared = field.clone().with_letter_family(phase.clone()).unwrap();
    assert_eq!(letter_family(&declared), phase);
    let rings = field.rings().len();
    let outside = FeatureFamily::new(vec![Feature::Phase {
        ring: rings,
        grain: 2,
    }])
    .unwrap();
    assert!(field.clone().with_letter_family(outside).is_err());
    let coprime = (2..=period + 1).find(|g| period % g != 0).unwrap();
    let undivided = FeatureFamily::new(vec![Feature::Phase {
        ring: 0,
        grain: coprime,
    }])
    .unwrap();
    assert!(field.clone().with_letter_family(undivided).is_err());
    let contacts = field.contacts().len();
    let beyond = FeatureFamily::new(vec![Feature::contact(&field, 0)]).unwrap();
    let missing = match beyond.features()[0].clone() {
        Feature::Contact { bound, .. } => FeatureFamily::new(vec![Feature::Contact {
            contact: contacts,
            bound,
        }])
        .unwrap(),
        Feature::Phase { .. } => unreachable!(),
    };
    assert!(field.with_letter_family(missing).is_err());
}

/// **A located register retains its advance law, and its cold restoration reads as the warm one**
/// (`LetterReader`'s advance law; the online-learning record §10): on a field whose receivers read
/// ring 0's phase class, a register receiving located occurrences (each class's digits on the kept
/// ring) writes its law with its clocks; the register continued from that text reads every later
/// phase, known targets included, exactly as the warm register does; its bits charge the law; and
/// digits for a class that disagree with the retained ones, or an identity step after a located
/// one, are refused.
#[test]
fn a_located_register_retains_its_advance_law_warm_and_cold() {
    use crate::hnn::receiving::{ActiveAddress, Feature, FeatureFamily, LetterReader};
    let field = campaign_field();
    let period = field.ring(0).period();
    let family = FeatureFamily::new(vec![Feature::Phase {
        ring: 0,
        grain: period,
    }])
    .unwrap();
    let current = Current::at_rest(&field);
    let mut warm = ActiveAddress::of_reader(
        2,
        LetterReader::of(&field, family.clone(), &current).unwrap(),
    );
    let digits = |class: usize| vec![(class as u64 + 1) % period, 0, 0, 0];
    let plain_bits = warm.reader().bits();
    for &class in &[0usize, 1, 0, 2, 1] {
        warm.receive_at(class, Some(&digits(class))).unwrap();
    }
    assert!(
        warm.reader().bits() > plain_bits,
        "the retained law is charged"
    );
    let mut text = String::new();
    warm.write(&mut text);
    let mut lines = text.lines();
    let head = lines.next().unwrap();
    let mut next = |_: &str| {
        lines
            .next()
            .ok_or(HnnError::ContinuingState { what: "a line" })
    };
    let cold = ActiveAddress::of_reader(2, LetterReader::of(&field, family, &current).unwrap())
        .continued(head, &mut next)
        .unwrap();
    for j in 0..3 {
        assert_eq!(
            cold.phase(&[1, 0], j).unwrap(),
            warm.phase(&[1, 0], j).unwrap(),
            "phase {j}"
        );
    }
    assert!(
        warm.phase(&[3], 1).is_err(),
        "a known target's class never received has no digits"
    );
    let mut disagreeing = warm.clone();
    assert!(
        disagreeing.receive_at(0, Some(&digits(1))).is_err(),
        "one chart's digits per class"
    );
    assert!(
        warm.receive(0).is_err(),
        "no identity step after a located one"
    );
    let before = warm.reader().clone();
    assert!(
        warm.receive_at(4, Some(&[period, 0, 0, 0])).is_err(),
        "a digit at or past its ring's period"
    );
    assert!(
        warm.receive_at(4, Some(&[])).is_err(),
        "digits short of the kept rings"
    );
    assert_eq!(warm.reader(), &before, "a refused occurrence moves nothing");
}

/// The current-window radial proposal and ordinary force share one certified eta.
/// Reconstruct the actual metric gradient, chart residual and both carry defects;
/// check the generalized balance, including W_old DeltaLambda and eta R H'.
#[test]
fn the_receiving_maps_descent_and_its_priors_move_are_read_apart() {
    use crate::compression::keys::frames::FrameFamily;
    use crate::compression::landmark::context::{BaseMeasure, StopPrior};
    use crate::geometry::RatVec3;
    use crate::geometry::screw::ScrewGenerator;
    use crate::hnn::constitution::Carrier;
    use crate::hnn::field::{ContactDeclaration, CribDeclaration, RingDeclaration};
    use crate::hnn::reference::Reference;
    use crate::hnn::{Encoded, Encoding, PassageChart};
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
        admittance: Rat::from_integer(BigInt::from(2)),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(7, vec![0]), ring(2, vec![0, 1])],
            contacts: vec![ContactDeclaration {
                from: 0,
                to: 1,
                channel: vec![(0, 0), (1, 1)],
                admittance: Rat::from_integer(BigInt::from(2)),
                exponent: Rat::from_integer(BigInt::from(2)),
            }],
            loops: Vec::new(),
            sources: vec![1],
            offsets: Vec::new(),
            alphabet: 2,
            step: Rat::one(),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture: 1,
                tolerance: rat(1, 16),
                founding: TreeFounding::FirstArrival { depth: 2 },
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let (tau, length) = (7usize, 120usize);
    let word: Vec<usize> = (0..length).map(|n| usize::from(n % tau == 5)).collect();
    let location = FrameFamily::pairs(9)
        .unwrap()
        .locate(2, &[word.clone()])
        .unwrap();
    let (_, carrying) = location
        .carrying()
        .find(|(helix, _)| helix.periods() == [7, 2])
        .unwrap();
    let located = PassageChart::located(carrying.location(), &[word.clone()]).unwrap();
    let encoding = Encoding::found(&located).unwrap();
    let encoded = Encoded::through(&encoding, &located, &field, &[word])
        .unwrap()
        .remove(0);
    let reference = Reference::new(64, u64::MAX);
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let feed = |resident: &mut crate::hnn::Resident,
                moment: Option<crate::hnn::MomentId>,
                part: &Encoded| {
        let mut moment = moment;
        let mut rest = part.part(0..part.len()).unwrap();
        loop {
            let (id, ingest) = reference.ingest(resident, moment.as_ref(), &rest).unwrap();
            moment = Some(id);
            let ingested = ingest.forward.into_present().unwrap();
            if ingested.carry_out {
                let admitted = resident.admitted().to_vec();
                reference.close_aeon(resident, &admitted).unwrap();
            }
            if ingested.cells == rest.len() {
                return moment.unwrap();
            }
            rest = rest.part(ingested.cells..rest.len()).unwrap();
        }
    };
    let moment = feed(&mut resident, None, &encoded.part(0..tau).unwrap());
    let phases = resident.admitted()[0].clone();
    let mut moves = 0;
    for n in tau..length {
        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let (staged, compared) = reference
            .compare(&mut resident, pending, &encoded.part(n..n + 1).unwrap())
            .unwrap();
        let deposit = compared.deposit.into_present().unwrap();
        let before = resident.constitution().clone();
        let reading = reference
            .deposit(&mut resident, staged)
            .unwrap()
            .deposit
            .into_present()
            .unwrap();
        let moved = reading
            .charts
            .iter()
            .find_map(|(locus, chart)| match (locus, &chart.prior) {
                (Locus::ReceivingMap(1), Some(prior)) if prior.to != prior.from => {
                    Some(prior.clone())
                }
                _ => None,
            });
        if let Some(prior) = moved {
            moves += 1;
            use crate::hnn::constitution::{LinearLocus, receiving_metric_samples};
            use crate::ratio::linear::ExactRatMatrix;
            let after = resident.constitution();
            let old = before.receiving_law(1).unwrap();
            let next = after.receiving_law(1).unwrap();
            let chart = reading
                .charts
                .iter()
                .find(|(locus, _)| *locus == Locus::ReceivingMap(1))
                .unwrap();
            let radial = chart
                .1
                .radial
                .as_ref()
                .expect("a moved prior has an explicit radial receipt");
            let eta = reading.linear_step(Locus::ReceivingMap(1));
            assert_eq!(radial.realized_step, eta);
            let power = |e: u32| Rat::from_integer(BigInt::one() << e as usize);
            let x = power(prior.from) / power(prior.to);
            assert_eq!(radial.proposed_factor, x);
            let ridge_delta = power(prior.to) - power(prior.from);
            let radial_direction = old.map().scaled(&(&x - Rat::one()));
            assert_eq!(radial.displacement, radial_direction.scaled(&eta));
            assert_eq!(
                radial.gram_balance,
                radial.displacement.multiply(&next.gram()).unwrap()
            );
            assert_eq!(radial.ridge_balance, old.map().scaled(&ridge_delta));

            let (rows, columns) = (old.map().rows(), old.map().columns());
            let raw = &deposit
                .linear()
                .iter()
                .find(|step| step.locus == LinearLocus::Receiving(1))
                .unwrap()
                .samples;
            let metric = receiving_metric_samples(raw);
            let samples = metric.as_deref().unwrap_or(raw);
            let mut observed_gram = ExactRatMatrix::zero(columns, columns).unwrap();
            let mut gradient = ExactRatMatrix::zero(rows, columns).unwrap();
            for sample in samples {
                let outer = |left: &[Rat], right: &[Rat]| {
                    ExactRatMatrix::shaped(
                        left.len(),
                        right.len(),
                        left.iter()
                            .map(|l| right.iter().map(|r| &sample.weight * l * r).collect())
                            .collect(),
                    )
                    .unwrap()
                };
                observed_gram = observed_gram
                    .add(&outer(&sample.feature, &sample.feature))
                    .unwrap();
                gradient = gradient
                    .add(&outer(&sample.covector, &sample.feature))
                    .unwrap();
            }
            let released = |carrier: Carrier, m: usize, n: usize| {
                let mut dense = vec![vec![Rat::zero(); n]; m];
                for (locus, c, index, value) in &reading.released {
                    if *locus == Locus::ReceivingMap(1) && *c == carrier {
                        dense[index / n][index % n] += value;
                    }
                }
                ExactRatMatrix::shaped(m, n, dense).unwrap()
            };
            let gram_carry = old
                .gram_remainder()
                .subtract(&next.gram_remainder())
                .unwrap()
                .subtract(&released(Carrier::Gram, columns, columns))
                .unwrap();
            let map_carry = old
                .map_remainder()
                .subtract(&next.map_remainder())
                .unwrap()
                .subtract(&released(Carrier::Map, rows, columns))
                .unwrap();
            let identity = ExactRatMatrix::identity(columns).unwrap();
            assert_eq!(
                next.gram(),
                old.gram()
                    .add(&observed_gram)
                    .unwrap()
                    .add(&identity.scaled(&ridge_delta))
                    .unwrap()
                    .add(&gram_carry)
                    .unwrap()
            );

            // The ordinary force is reconstructed independently from actual metric
            // samples and the published chart. The radial proposal acts on W_old,
            // never on the map after an independently certified ordinary descent.
            let ordinary_direction = gradient.multiply(&next.solved()).unwrap();
            assert_eq!(
                next.map().subtract(old.map()).unwrap(),
                ordinary_direction
                    .add(&radial_direction)
                    .unwrap()
                    .scaled(&eta)
                    .add(&map_carry)
                    .unwrap()
            );
            let residual = identity
                .subtract(&next.solved().multiply(&next.gram()).unwrap())
                .unwrap();
            let rho = gradient.multiply(&residual).unwrap().scaled(&eta);
            let left = next
                .map()
                .multiply(&next.gram())
                .unwrap()
                .subtract(
                    &old.map()
                        .multiply(&old.gram())
                        .unwrap()
                        .add(&old.map().multiply(&observed_gram).unwrap())
                        .unwrap()
                        .add(&gradient.scaled(&eta))
                        .unwrap(),
                )
                .unwrap();
            let right = old
                .map()
                .multiply(&gram_carry)
                .unwrap()
                .add(&map_carry.multiply(&next.gram()).unwrap())
                .unwrap()
                .subtract(&rho)
                .unwrap()
                .add(&radial.ridge_balance)
                .unwrap()
                .add(&radial.gram_balance)
                .unwrap();
            assert_eq!(
                left,
                right,
                "generalized predeposit radial balance at commit {}",
                after.commit()
            );

            // This replay has its own eta and old ridge; it is an ordinary-law
            // control, not an intermediate stage of the actual joint publication.
            let (_, ordinary_reading) = before.without_prior_pairs().deposited(&deposit).unwrap();
            assert!(
                ordinary_reading
                    .charts
                    .iter()
                    .filter(|(locus, _)| *locus == Locus::ReceivingMap(1))
                    .all(|(_, chart)| chart.radial.is_none() && chart.prior.is_none())
            );
        }
        feed(
            &mut resident,
            Some(moment),
            &encoded.part(n..n + 1).unwrap(),
        );
    }
    assert!(moves > 0);
}

/// [the outage L3] **The receiving section's reading** ([`crate::hnn::receiving::section_bits`]) on
/// the chain's rings (periods 4, 3, 2): its width is `3 σ(n)`, the partition's declared width; an
/// anchor at rest reads rest at every point; node 0 at `(1, 0)` alone on the receiver (period 2)
/// reads the mean mode `(½, 0)` and the alternating mode `(½, 0)` then `(−½, 0)`, the far sheets of
/// both axes; a quarter turn `(w, u) ↦ (−u, w)` of every node keeps each rest letter and flips
/// exactly one sheet letter of every other point (the quadrant's Gray code); and an anchor off the
/// ring's width is refused. The section reads the anchor in the passage frame, so it takes no
/// clock.
#[test]
fn receiving_section_reads_each_mode_over_its_cycle() {
    use crate::hnn::receiving::{ObservationPartition, SECTION_LETTERS, section_bits};
    let field = chain();
    let rest = Current::at_rest(&field);
    assert!(rest.lift().iter().all(Zero::is_zero));
    let mut draw = Draw::new(41);
    for ring in 0..field.rings().len() {
        let receiving = field.ring(ring);
        let width = receiving.width();
        let n = receiving.period();
        let points: u64 = (1..=n).filter(|d| n.is_multiple_of(*d)).sum();
        let bits = ObservationPartition::ReceivingSection.outcome_bits(&field, ring);
        assert_eq!(bits, SECTION_LETTERS * points as usize);
        let at_rest = section_bits(&field, ring, &vec![Rat::zero(); width]).unwrap();
        assert_eq!(at_rest.len(), bits);
        for point in at_rest.chunks(SECTION_LETTERS) {
            assert_eq!(point, [true, false, false]);
        }
        let anchor: Vec<Rat> = (0..width)
            .map(|_| rat(draw.below(9) as i64 - 4, 1 + draw.below(3) as i64))
            .collect();
        let read = section_bits(&field, ring, &anchor).unwrap();
        assert_eq!(read.len(), bits);
        let turned: Vec<Rat> = anchor
            .chunks(2)
            .flat_map(|node| [-node[1].clone(), node[0].clone()])
            .collect();
        let quarter = section_bits(&field, ring, &turned).unwrap();
        for (a, b) in read
            .chunks(SECTION_LETTERS)
            .zip(quarter.chunks(SECTION_LETTERS))
        {
            assert_eq!(a[0], b[0]);
            if !a[0] {
                assert_eq!(usize::from(a[1] != b[1]) + usize::from(a[2] != b[2]), 1);
            }
        }
        assert!(section_bits(&field, ring, &anchor[1..]).is_err());
    }
    let receiver = field.receivers()[0].ring;
    let mut anchor = vec![Rat::zero(); field.ring(receiver).width()];
    anchor[0] = Rat::one();
    let read = section_bits(&field, receiver, &anchor).unwrap();
    let flags = |bits: &[bool]| bits.iter().map(|&b| u8::from(b)).collect::<Vec<_>>();
    assert_eq!(flags(&read), [0, 0, 0, 0, 0, 0, 0, 1, 1]);
}

/// A saved residual address may be longer than its tree's present need. Its refused meet
/// must happen before the ingest changes a handle, a source moment or the shared Current.
#[test]
fn a_refused_residual_address_meet_preserves_the_resident() {
    let field = residual_receiving_field();
    let source = field.sources()[0];
    let reference = Reference::new(64, u64::MAX);
    let opening = Constitution::initial(&field, u64::MAX).unwrap();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    reference
        .ingest(&mut resident, None, &encoded(&field, &[]))
        .unwrap();
    let saved = resident.continuing_state(source).unwrap();
    let mut changed = false;
    let passage = saved
        .passage()
        .unwrap()
        .lines()
        .map(|line| {
            if !changed && line.starts_with("address ") {
                changed = true;
                format!("{line} b")
            } else {
                line.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    assert!(changed);
    let saved = saved.with_passage(Some(passage));
    let mut restored = reference
        .mount_continued(&field, &Current::at_rest(&field), opening, &saved)
        .unwrap();
    assert_eq!(restored.address().depth(), 2);
    let before = restored.continuing_state(source).unwrap().to_text();
    let read = reference.read(&restored).unwrap();
    let bits = restored.state_bits();
    let error = reference
        .ingest(&mut restored, None, &encoded(&field, &[0]))
        .unwrap_err();
    assert!(matches!(
        error,
        HnnError::Shape {
            what: "an address need below the register's",
            ..
        }
    ));
    assert_eq!(restored.continuing_state(source).unwrap().to_text(), before);
    assert_eq!(reference.read(&restored).unwrap(), read);
    assert_eq!(restored.state_bits(), bits);
}
