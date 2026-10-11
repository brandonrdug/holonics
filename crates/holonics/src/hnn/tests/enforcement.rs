//! G14, the library enforcing composition through its public interface (the enforcement record): each
//! misuse Codex's source audit found is refused, typed, before anything moves.

use super::learning::chain;
use crate::hnn::HnnError;
use crate::hnn::field::Current;
use crate::hnn::port::{ExecutionPort, Handle};
use crate::hnn::reference::Reference;
use crate::hnn::tests::support::encoded;

/// **Handles do not alias across residents** (G14 §2). Two residents mounted on one field issue the
/// same local numbers; each handle is admitted only by the occurrence that issued it. A pending ratio
/// and a staged deposit of one are refused on the other with `ForeignHandle`, and the refused
/// resident's own slot stays open and compares.
#[test]
fn a_handle_of_one_resident_is_refused_on_another() {
    let field = chain();
    let reference = Reference::campaign_one();
    let mut a = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let mut b = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    assert_ne!(a.occurrence(), b.occurrence());
    let cells = encoded(&field, &[1, 2, 0, 3, 1]);
    let (moment_a, _) = reference.ingest(&mut a, None, &cells).unwrap();
    let (moment_b, _) = reference.ingest(&mut b, None, &cells).unwrap();
    // The same local number: under the retired `PendingId(pub u64)` these were one handle.
    assert_eq!(moment_a.number(), moment_b.number());
    assert_ne!(moment_a, moment_b);
    let phases = a.admitted()[0].clone();
    let (pending_a, _) = reference.refine(&mut a, &moment_a, &phases).unwrap();
    let (pending_b, _) = reference.refine(&mut b, &moment_b, &phases).unwrap();
    assert_eq!(pending_a.number(), pending_b.number());
    let target = encoded(&field, &[1, 0]);
    assert!(matches!(
        reference.refine(&mut b, &moment_a, &phases),
        Err(HnnError::ForeignHandle { handle: Handle::Moment(h), resident }) if h == moment_a && resident == b.occurrence()
    ));
    assert!(matches!(
        reference.compare(&mut b, pending_a, &target),
        Err(HnnError::ForeignHandle { .. })
    ));
    let (staged_a, _) = reference.compare(&mut a, pending_a, &target).unwrap();
    let (staged_b, _) = reference.compare(&mut b, pending_b, &target).unwrap();
    assert_eq!(staged_a.number(), staged_b.number());
    assert!(matches!(
        reference.deposit(&mut b, staged_a),
        Err(HnnError::ForeignHandle { .. })
    ));
    assert!(matches!(
        reference.discard(&mut b, Handle::Staged(staged_a)),
        Err(HnnError::ForeignHandle { .. })
    ));
    // B's own staged deposit is untouched by the refusals.
    let commit = b.constitution().commit();
    reference.deposit(&mut b, staged_b).unwrap();
    assert!(b.constitution().commit() >= commit);
}

/// **A fork is a new occurrence** (G14 §2; the endgame record §3h). The origin's handles are refused
/// on the fork until the fork re-issues them; it re-issues exactly what the origin issued before the
/// fork, and a handle the origin issues afterwards is refused, since its number may name another slot
/// in the fork.
#[test]
fn a_fork_reissues_only_what_its_origin_issued_before_it() {
    let field = chain();
    let reference = Reference::campaign_one();
    let mut origin = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut origin, None, &encoded(&field, &[1, 2, 0, 3, 1]))
        .unwrap();
    let phases = origin.admitted()[0].clone();
    let (before, _) = reference.refine(&mut origin, &moment, &phases).unwrap();
    let mut fork = origin.fork().unwrap();
    assert_ne!(fork.occurrence(), origin.occurrence());
    let target = encoded(&field, &[1, 0]);
    assert!(matches!(
        reference.compare(&mut fork, before, &target),
        Err(HnnError::ForeignHandle { .. })
    ));
    let copied = fork.reissued(before).unwrap();
    assert_eq!(copied.number(), before.number());
    let (after, _) = reference.refine(&mut origin, &moment, &phases).unwrap();
    assert!(matches!(fork.reissued(after), Err(HnnError::ForeignHandle { .. })));
    // The fork's own next refine takes the number the origin's `after` took: a different slot.
    let fork_moment = fork.reissued(moment).unwrap();
    let (own, _) = reference.refine(&mut fork, &fork_moment, &phases).unwrap();
    assert_eq!(own.number(), after.number());
    assert_ne!(own, after);
    let (_, on_fork) = reference.compare(&mut fork, copied, &target).unwrap();
    let (_, on_origin) = reference.compare(&mut origin, before, &target).unwrap();
    assert_eq!(on_fork.forward, on_origin.forward);
}

/// **A remount re-issues its restored moment; the saved handle is not admitted** (G14 §2; the endgame
/// record §3h: a restored resident is a new occurrence). The saved local count continues as a count,
/// so the re-issued moment keeps its number, under the remount's own occurrence.
#[test]
fn a_remount_reissues_its_moment_and_refuses_the_saved_handle() {
    use crate::hnn::constitution::{Constitution, ContinuingState};
    let field = chain();
    let reference = Reference::campaign_one();
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[1, 2, 0]))
        .unwrap();
    let ring = field.sources()[0];
    let state = ContinuingState::from_text(&resident.continuing_state(ring).unwrap().to_text()).unwrap();
    let opening = Constitution::initial(&field, reference.census().budget).unwrap();
    let mut restored = reference
        .mount_continued(&field, &Current::at_rest(&field), opening, &state)
        .unwrap();
    assert_ne!(restored.occurrence(), resident.occurrence());
    let cells = encoded(&field, &[3]);
    assert!(matches!(
        reference.ingest(&mut restored, Some(&moment), &cells),
        Err(HnnError::ForeignHandle { .. })
    ));
    let reissued: Vec<_> = restored.moments().collect();
    assert_eq!(reissued.len(), 1);
    assert_eq!(reissued[0].number(), moment.number());
    assert!(restored.reissued(moment).is_err(), "a remount is no fork of the saved resident");
    let (continued, _) = reference.ingest(&mut restored, Some(&reissued[0]), &cells).unwrap();
    assert_eq!(continued, reissued[0]);
}

/// One compared window on a fresh resident of the chain: the resident, its moment and phases, and the
/// staged deposit with the compare's return.
fn compared_once(
    reference: &Reference,
) -> (
    crate::hnn::reference::Resident,
    crate::hnn::port::StagedId,
    crate::hnn::port::CompareReturn,
) {
    let field = chain();
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[1, 2, 0, 3, 1]))
        .unwrap();
    let phases = resident.admitted()[0].clone();
    let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let (staged, compared) = reference
        .compare(&mut resident, pending, &encoded(&field, &[1, 0]))
        .unwrap();
    (resident, staged, compared)
}

/// **A deposit is published only on its own material, by the resident that compared it** (G14 §3).
/// A second resident mounted on the same founding holds the equal constitution at the same commit:
/// the material binds by value, so only the cut refuses it there; other material at the same commit is
/// refused by the material itself.
#[test]
fn a_deposit_is_published_only_on_its_material_by_its_resident() {
    use crate::hnn::Constitution;
    let reference = Reference::campaign_one();
    let field = chain();
    let (mut a, staged, compared) = compared_once(&reference);
    let b = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let deposit = compared.deposit;
    assert_eq!(deposit.cut(), Some(a.occurrence()));
    assert_eq!(a.constitution(), b.constitution());
    assert!(deposit.produced_on(b.constitution()));
    assert!(matches!(
        b.constitution().published(&deposit, &b.retention(), b.issuer()),
        Err(HnnError::ForeignDeposit { commit: 0 })
    ));
    let other: Constitution = super::learning::generic(&field, 31);
    assert_eq!(other.commit(), a.constitution().commit());
    assert!(matches!(
        other.deposited(&deposit),
        Err(HnnError::ForeignDeposit { commit: 0 })
    ));
    // Another issuer cannot restage it: the cut is the comparing resident's.
    assert!(matches!(
        b.issuer().stage(deposit.clone()),
        Err(HnnError::ForeignDeposit { .. })
    ));
    let (successor, _) = a
        .constitution()
        .published(&deposit, &a.retention(), a.issuer())
        .unwrap();
    assert_eq!(successor.commit(), a.constitution().commit() + 1);
    reference.deposit(&mut a, staged).unwrap();
}

/// **A return is composed only under its own comparison** (G14 §4): the composition takes the
/// comparison `compare_phase` issued, and refuses a return whose source covector is another
/// comparison's on the same pending read, or a comparison read at another commit.
#[test]
fn a_return_is_composed_only_under_its_own_comparison() {
    use super::learning::{generic, moment, phases};
    use crate::hnn::pending::PendingRatio;
    use crate::hnn::receiving::ActiveAddress;
    use crate::hnn::reference::{ComparePhase, compare_phase, compose};
    use crate::hnn::WordOpening;
    use crate::hnn::field::ConstitutionRead;
    let field = chain();
    let theta = generic(&field, 65);
    let (current, open) = moment(&field, 66, 13);
    let phases = phases(&field, &theta, &current);
    let pending = PendingRatio::produce(
        &current,
        &open,
        &ActiveAddress::boundary(phases.depth()),
        &phases,
        theta.commit(),
    )
    .unwrap();
    let compared = |targets: &[usize]| -> ComparePhase {
        let (_, faces) = pending.read(&field, &theta).unwrap();
        let against = pending.against(&theta, &faces, targets).unwrap();
        compare_phase(&field, &theta, &pending, against, &encoded(&field, targets)).unwrap()
    };
    let (a, b) = (compared(&[2, 1]), compared(&[1, 0]));
    assert_ne!(a.covector, b.covector);
    let (word, _) = pending.read(&field, &theta).unwrap();
    let back = word
        .pull_back(
            &a.covector,
            theta.receiving_map(phases.ring()).unwrap(),
            &pending.anchor()[phases.ring()],
            &phases,
        )
        .unwrap();
    assert!(compose(&field, &theta, &pending, &WordOpening::Rest, &back, &a.comparison).is_ok());
    assert!(matches!(
        compose(&field, &theta, &pending, &WordOpening::Rest, &back, &b.comparison),
        Err(HnnError::Unadmitted { .. })
    ));
    // The same comparison against other material at another commit.
    let (moved, _) = theta
        .deposited(&compose(&field, &theta, &pending, &WordOpening::Rest, &back, &a.comparison).unwrap().1)
        .unwrap();
    assert_eq!(moved.commit(), theta.commit() + 1);
    assert!(matches!(
        compose(&field, &moved, &pending, &WordOpening::Rest, &back, &a.comparison),
        Err(HnnError::Unadmitted { .. })
    ));
}

/// **A fork after a compare is refused until its staged deposit settles** (G14 §2): a staged deposit is
/// its comparing occurrence's, so `fork` refuses it, and `fork_unstaged` names the fork that leaves it
/// behind (its re-issued staged handle reaches no slot there).
#[test]
fn a_fork_after_a_compare_is_refused_until_its_staged_deposit_settles() {
    let reference = Reference::campaign_one();
    let (mut a, staged, _) = compared_once(&reference);
    assert!(matches!(a.fork(), Err(HnnError::Unadmitted { .. })));
    let mut fork = a.fork_unstaged().unwrap();
    let copied = fork.reissued(staged).unwrap();
    assert!(matches!(
        reference.deposit(&mut fork, copied),
        Err(HnnError::UnknownHandle { .. })
    ));
    reference.deposit(&mut a, staged).unwrap();
    assert!(a.fork().is_ok());
}

/// **A declaration replaces only founding material; a new founding is named** (G14 §5). After one
/// deposit the receiving map and its landmark tree have learned: `with_ports` and `with_tree` refuse
/// them, typed, while the same declarations on the founding pass. `refounded_ports` founds the whole
/// locus anew, its learned tree at its founding, and advances the commit; a ring off the
/// constitution is refused before any index.
#[test]
fn a_declaration_on_learned_material_is_refused_and_a_refounding_is_named() {
    use crate::hnn::Constitution;
    use crate::hnn::constitution::Locus;
    use crate::hnn::field::ConstitutionRead;
    let reference = Reference::campaign_one();
    let field = chain();
    let (mut a, staged, _) = compared_once(&reference);
    let ring = a.admitted()[0].ring();
    reference.deposit(&mut a, staged).unwrap();
    let theta = a.constitution().clone();
    let locus = Locus::ReceivingMap(ring);
    assert!(!theta.at_founding(locus));
    let map = theta.receiving_map(ring).unwrap().clone();
    assert!(matches!(
        theta.clone().with_ports(ring, None, None, Some(map.clone())),
        Err(HnnError::LearnedMaterial { locus: at }) if at == locus
    ));
    let tree = theta.landmarks(ring).expect("the receiving ring's tree").clone();
    assert_ne!(tree, tree.founding(), "the deposit grew the tree");
    assert!(matches!(
        theta.clone().with_tree(ring, tree.founding()),
        Err(HnnError::LearnedMaterial { locus: at }) if at == locus
    ));
    let founding = Constitution::initial(&field, reference.census().budget).unwrap();
    assert!(founding.at_founding(locus));
    assert!(founding.clone().with_ports(ring, None, None, Some(map.clone())).is_ok());
    let (refounded, reading) = theta
        .clone()
        .refounded_ports(ring, None, None, Some(map.clone()))
        .unwrap();
    assert_eq!(refounded.commit(), theta.commit() + 1);
    assert!(refounded.at_founding(locus));
    assert_eq!(refounded.landmarks(ring), Some(&tree.founding()));
    assert_eq!(reading.loci, vec![locus]);
    assert!(reading.before[0] > reading.after[0], "the learned material released: {reading:?}");
    assert!(matches!(
        theta.clone().refounded_ports(field.rings().len(), None, None, Some(map)),
        Err(HnnError::Shape { .. })
    ));
}

/// **A held release is a typed non-emission** (G14 §7): under a holding rule the release returns
/// the decision the rule returned, the width and the unresolved fibres it was read on, never a
/// successful empty forward.
#[test]
fn a_held_release_is_a_typed_non_emission() {
    use crate::hnn::port::Emission;
    use crate::receiver::release::{BeyondTolerance, DecisionRule, ReleaseReturn, WithinTolerance};
    let field = chain();
    let reference = Reference::campaign_one();
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[1, 2, 0, 3, 1]))
        .unwrap();
    let phases = resident.admitted()[0].clone();
    let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let hold = DecisionRule::new("hold", WithinTolerance::Hold, BeyondTolerance::Hold);
    let returned = reference.release(&mut resident, &pending, &hold).unwrap();
    let Emission::Held { decision, unresolved, .. } = &returned.forward else {
        panic!("a holding rule emits nothing: {:?}", returned.forward);
    };
    assert_eq!(decision, &ReleaseReturn::Hold);
    assert_eq!(unresolved, &returned.receipt.unresolved);
    let release = DecisionRule::new("release", WithinTolerance::Release, BeyondTolerance::Hold);
    let emitted = reference.release(&mut resident, &pending, &release).unwrap();
    assert!(emitted.forward.released().is_some() || matches!(emitted.forward, Emission::Held { .. }));
}
