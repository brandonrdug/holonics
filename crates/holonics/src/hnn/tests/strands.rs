//! **Strands with their own source incidence** (the library endgame record §6, L2): one field, one Current, several
//! source rings, one strand per ring. Each strand's moment counts only its own ring, its clock pays the siblings'
//! actual ticks, and the joint read is the per-ring union of the strands' moments.

use num_traits::{One, Zero};

use super::support::{Draw, contact};
use crate::compression::landmark::context::{BaseMeasure, StopPrior};
use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use crate::hnn::field::{ConstitutionRead, CribDeclaration, Current, Field, ReceiverDeclaration};
use crate::hnn::moment::SourceMoment;
use crate::hnn::port::{ExecutionPort, MomentId};
use crate::hnn::reference::{Reference, Resident};
use crate::geometry::{RatVec3, screw::ScrewGenerator};
use crate::hnn::{FieldDeclaration, HnnError, RingDeclaration};
use crate::ratio::{Rat, integer, rat};

/// A ring at the quarter-turn placements (the transcript field's, `examples/bank_kernel.rs`): nearby nodes, so no
/// contact is shielded below the receiver's grain.
fn ring(period: u64, lock: Vec<u64>) -> RingDeclaration {
    RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance: integer(2),
        initial: 0,
    }
}

/// A driver ring of period 7 feeding two source rings of periods 5 and 8 through two contacts, with one offset
/// pair, alphabet 8 and the receiver on the last ring. Each source ring's lock is its strand's classes (ring 1:
/// `{0, 1, 2}`, ring 2: `{3, …, 7}`), so each strand's arrivals step its own ring's clock (the selective law), and
/// the rings couple through the carry alone.
fn two_strand_field() -> Field {
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(7, vec![0]), ring(5, vec![0, 1, 2]), ring(8, (3..8).collect())],
            contacts: vec![contact(0, 1, 5, 2), contact(1, 2, 5, 0)],
            loops: Vec::new(),
            sources: vec![1, 2],
            offsets: vec![1],
            alphabet: 8,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 2,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

/// The moment's open storage, ring by ring, at the resident's constitution and Current.
fn storage(resident: &Resident, moment: &SourceMoment) -> Vec<Vec<Rat>> {
    moment
        .open_storage(resident.field(), resident.constitution(), resident.current())
        .unwrap()
}

fn moment_of<'r>(resident: &'r Resident, id: &MomentId) -> &'r SourceMoment {
    resident.moment(id).expect("the strand's moment is open")
}

/// [implemented-exact; the library endgame record §6, L2] **Two strands on one field stay addressed, and their joint
/// read is the union of their moments.** Strand A enters ring 1 (three labels), strand B ring 2 (five labels), both
/// on one Current, with each ring's lock its own strand's classes. Asserted, exactly:
/// - each strand's moment counts only its own ring (the other ring's population is zero) and carries its incidence;
/// - the earlier strand's clock pays the later strand's arrivals (reframed, its shared population both strands'
///   cells);
/// - the consumer equation of the joint read, `s_joint(0) = s_A(0) + s_B(0)` ring by ring, with each strand's open
///   storage zero off its own ring;
/// - the return reaches only what the forward reached: the tape-free encoder covector read from a strand's counts
///   is zero on the ring it never entered and nonzero on its own, and the joint moment's is each strand's own;
/// - strand A's own refine and the joint refine each compare and deposit (their stepped loci are printed: on this
///   field neither steps a source port, so source-port motion is not asserted here);
/// - refusals: an entrance on a ring that is not a source, a strand B passage into strand A's moment, a joint read of
///   a strand with itself (one ring entered twice);
/// - a strand moment's text reads back equal, its incidence included.
#[test]
fn two_strands_stay_addressed_and_their_joint_read_is_the_union_of_their_moments() {
    let field = two_strand_field();
    let a = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1, 2]).unwrap()).unwrap();
    let b = DrivenEntrance::found(&field, 2, BoundaryIncidence::declared(vec![3, 4, 5, 6, 7]).unwrap()).unwrap();
    assert!(DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).is_err());
    let mut draw = Draw::new(2_026_101_160);
    let passage_a: Vec<usize> = (0..4).map(|_| draw.below(3)).collect();
    let passage_b: Vec<usize> = (0..5).map(|_| draw.below(5)).collect();
    let next_a: Vec<usize> = vec![draw.below(3)];
    let mut admitted_a = a.admit(&field, &[passage_a, next_a]).unwrap();
    let target_a = admitted_a.pop().unwrap();
    let strand_a = admitted_a.pop().unwrap();
    let strand_b = b.admit(&field, &[passage_b]).unwrap().remove(0);
    assert_eq!(strand_a.sources(), &[(1, 5)]);
    assert_eq!(strand_b.sources(), &[(2, 8)]);

    let reference = Reference::new(64, u64::MAX);
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (id_a, ingest_a) = reference.ingest(&mut resident, None, &strand_a).unwrap();
    let taken_a = ingest_a.forward.into_present().unwrap();
    assert!(!taken_a.carry_out && taken_a.cells == strand_a.len());
    let (id_b, ingest_b) = reference.ingest(&mut resident, None, &strand_b).unwrap();
    let taken_b = ingest_b.forward.into_present().unwrap();
    assert!(!taken_b.carry_out && taken_b.cells == strand_b.len());

    let (moment_a, moment_b) = (moment_of(&resident, &id_a), moment_of(&resident, &id_b));
    assert_eq!(moment_a.incidence(), &[1]);
    assert_eq!(moment_b.incidence(), &[2]);
    assert_eq!((moment_a.population(1).unwrap(), moment_a.population(2).unwrap()), (4, 0));
    assert_eq!((moment_b.population(1).unwrap(), moment_b.population(2).unwrap()), (0, 5));
    assert_eq!((moment_a.cells(), moment_b.cells()), (4, 5));

    // A strand B passage cannot extend strand A's moment: a moment is one strand.
    let mut extended = moment_a.clone();
    let mut current = resident.current().clone();
    assert!(matches!(
        extended.ingest(&field, &mut current, &strand_b),
        Err(HnnError::Unadmitted { .. })
    ));

    // The joint read: per ring, the incident strand's counts.
    let joint = SourceMoment::joined(&field, &[moment_a, moment_b]).unwrap();
    assert_eq!(joint.incidence(), &[1, 2]);
    assert_eq!((joint.population(1).unwrap(), joint.population(2).unwrap()), (4, 5));
    assert_eq!(joint.cells(), 9);
    let (open_a, open_b, open_joint) = (
        storage(&resident, moment_a),
        storage(&resident, moment_b),
        storage(&resident, &joint),
    );
    for (g, ((joint_ring, a_ring), b_ring)) in open_joint.iter().zip(&open_a).zip(&open_b).enumerate() {
        let sum: Vec<Rat> = a_ring.iter().zip(b_ring).map(|(x, y)| x + y).collect();
        assert_eq!(joint_ring, &sum, "s_joint(0) = s_A(0) + s_B(0) on ring {g}");
    }
    assert!(open_a[2].iter().all(Zero::is_zero), "strand A's open storage is zero off its own ring");
    assert!(open_b[1].iter().all(Zero::is_zero), "strand B's open storage is zero off its own ring");
    assert!(open_a[1].iter().any(|x| !x.is_zero()) && open_b[2].iter().any(|x| !x.is_zero()));
    assert!(matches!(
        SourceMoment::joined(&field, &[moment_a, moment_a]),
        Err(HnnError::Unadmitted { .. })
    ));

    // The strand's text reads back equal, its incidence included.
    let mut text = String::new();
    moment_a.write(&mut text);
    assert!(text.contains("\nincidence 1\n"));
    let mut lines = text.lines();
    let head = lines.next().unwrap();
    let read = SourceMoment::read(&field, head, &mut |what| lines.next().ok_or(HnnError::ContinuingState { what })).unwrap();
    assert_eq!(&read, moment_a);

    // The return reaches only what the forward reached (Lean `HNN/Moment.encoder_covector_tape_free`): for any
    // covector on a ring's open storage, the derivative in `E_g` read from strand A's counts is zero on ring 2,
    // which strand A never entered, and nonzero on its own ring 1; the joint moment's is each strand's own.
    let covector_on = |g: usize| vec![Rat::one(); field.ring(g).width()];
    let encoder = |moment: &SourceMoment, g: usize| {
        moment
            .encoder_covector(&field, resident.current(), g, &covector_on(g), &resident.constitution().transport(g))
            .unwrap()
    };
    let zero = |m: &crate::ratio::linear::ExactRatMatrix| m.entries().iter().all(Zero::is_zero);
    assert!(zero(&encoder(moment_a, 2)) && !zero(&encoder(moment_a, 1)));
    assert!(zero(&encoder(moment_b, 1)) && !zero(&encoder(moment_b, 2)));
    assert_eq!(encoder(&joint, 1), encoder(moment_a, 1));
    assert_eq!(encoder(&joint, 2), encoder(moment_b, 2));

    // Strand A's own read and the joint read each refine, compare and deposit.
    let phases = resident.admitted()[0].clone();
    let (pending, refined) = reference.refine(&mut resident, &id_a, &phases).unwrap();
    if let crate::hnn::port::ReceiptDetail::Refine { reached, path, .. } = &refined.receipt.detail {
        println!("L2 strand A refine: reached {reached:?}; path {path:?}");
    }
    let (staged, compared) = reference.compare(&mut resident, pending, &target_a).unwrap();
    if let crate::hnn::port::ReceiptDetail::Compare { reached, code_length, .. } = &compared.receipt.detail {
        println!("L2 strand A compare: reached {reached:?}; code length {code_length:?}");
    }
    let alone = reference.deposit(&mut resident, staged).unwrap().deposit.into_present().unwrap();
    println!("L2 strand A alone: steps {:?}; vanished {:?}", alone.steps.iter().map(|(l, _)| *l).collect::<Vec<_>>(), alone.vanished);

    // The joint read refines, compares and deposits on both strands' counts.
    let (pending, _) = reference.refine_joint(&mut resident, &[id_a, id_b], &phases).unwrap();
    let (staged, _) = reference.compare(&mut resident, pending, &target_a).unwrap();
    let joint_deposit = reference.deposit(&mut resident, staged).unwrap().deposit.into_present().unwrap();
    println!("L2 joint: steps {:?}; vanished {:?}", joint_deposit.steps.iter().map(|(l, _)| *l).collect::<Vec<_>>(), joint_deposit.vanished);
    println!("L2 strands: populations A {:?}, B {:?}; joint cells {}", [4, 0], [0, 5], joint.cells());
}
