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
    use crate::hnn::reference::Successors;
    let reference = Reference::campaign_one();
    let field = chain();
    let (mut a, staged, compared) = compared_once(&reference);
    let mut b = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let deposit = compared.deposit;
    assert_eq!(deposit.cut(), Some(a.occurrence()));
    assert_eq!(a.constitution(), b.constitution());
    assert!(deposit.produced_on(b.constitution()));
    assert!(matches!(
        Successors::of(b.constitution(), &deposit, &b.retention(), b.issuer()),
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
        b.issuer_mut().stage(deposit.clone()),
        Err(HnnError::ForeignDeposit { .. })
    ));
    let successors =
        Successors::of(a.constitution(), &deposit, &a.retention(), a.issuer()).unwrap();
    assert_eq!(successors.moved().commit(), a.constitution().commit() + 1);
    reference.deposit(&mut a, staged).unwrap();
}

/// **A return is composed only under the comparison it was bound to** (G14 §4; Codex's d8b963a4,
/// bfc7da55): `compare_phase` issues a comparison that carries its producer (the material, pending
/// read, opening and faces it compared), and a return composes only under that very comparison, from
/// its own covector. It refuses an unbound return (the raw differential tool's, or any authored one), a
/// return bound to another comparison of the same pending read, a comparison of another pending read
/// at the same commit and anchor (another source moment), the same with the gradients rewritten to that
/// read's own, and a comparison of other material at the same commit.
#[test]
fn a_return_is_composed_only_under_its_own_comparison() {
    use super::learning::{generic, moment, phases};
    use crate::hnn::pending::PendingRatio;
    use crate::hnn::receiving::ActiveAddress;
    use crate::hnn::reference::{ComparePhase, compare_phase, compose};
    use crate::hnn::{Constitution, WordOpening};
    use crate::hnn::field::ConstitutionRead;
    let field = chain();
    let theta = generic(&field, 65);
    let other_material = generic(&field, 66);
    assert_eq!(other_material.commit(), theta.commit());
    let (current, open) = moment(&field, 66, 13);
    let (_, other_open) = moment(&field, 99, 13);
    let phases = phases(&field, &theta, &current);
    let produce = |source| {
        PendingRatio::produce(
            &current,
            source,
            &ActiveAddress::boundary(phases.depth()),
            &phases,
            theta.commit(),
        )
        .unwrap()
    };
    let (pending, other) = (produce(&open), produce(&other_open));
    assert_eq!(pending.anchor(), other.anchor());
    assert_ne!(pending, other);
    let rest = WordOpening::Rest;
    let compared = |material: &Constitution, ratio: &PendingRatio, targets: &[usize]| -> ComparePhase {
        let (_, faces) = ratio.read(&field, material).unwrap();
        let against = ratio.against(material, &faces, targets).unwrap();
        compare_phase(&field, material, ratio, &rest, against, &encoded(&field, targets)).unwrap()
    };
    let returned = |material: &Constitution, ratio: &PendingRatio, phase: &ComparePhase| {
        let (word, _) = ratio.read(&field, material).unwrap();
        word.pull_back(
            &phase.covector,
            material.receiving_map(phases.ring()).unwrap(),
            &ratio.anchor()[phases.ring()],
            &phases,
        )
        .unwrap()
    };
    let (a, b) = (compared(&theta, &pending, &[2, 1]), compared(&theta, &pending, &[1, 0]));
    assert_ne!(a.covector, b.covector);
    let raw = returned(&theta, &pending, &a);
    assert!(!raw.is_bound());
    assert!(matches!(compose(&raw, &a.comparison), Err(HnnError::Unadmitted { .. })));
    let back = raw.bound_to(&a.comparison);
    let (_, deposit) = compose(&back, &a.comparison).unwrap();
    // The common issuance (`receiver::reception::comparison`): the deposit carries the witness of
    // the very comparison it was composed under, which its publication checks; an equal-valued
    // comparison issued again is another issuance, and the witness does not witness it.
    let witness = deposit.comparison_witness().expect("composed under a comparison");
    assert!(witness == &a.comparison.witness());
    assert!(deposit.produced_on(&theta));
    assert!(matches!(compose(&back, &b.comparison), Err(HnnError::Unadmitted { .. })));
    // A second comparison with the same targets on the same read is another occurrence.
    let again = compared(&theta, &pending, &[2, 1]);
    assert_eq!(again.covector, a.covector);
    assert!(matches!(compose(&back, &again.comparison), Err(HnnError::Unadmitted { .. })));
    assert!(witness != &again.comparison.witness(), "an equal comparison issued again is another issuance");
    // Cross-producer reuse at the same commit and anchor: another source moment's pending read.
    let c = compared(&theta, &other, &[2, 1]);
    assert!(matches!(compose(&back, &c.comparison), Err(HnnError::Unadmitted { .. })));
    let mut rewritten = back.clone();
    rewritten.reads = rewritten
        .reads
        .iter()
        .zip(c.covector.logits())
        .map(|((feature, _), gradient)| (feature.clone(), gradient.clone()))
        .collect();
    assert!(matches!(compose(&rewritten, &c.comparison), Err(HnnError::Unadmitted { .. })));
    let own = returned(&theta, &other, &c).bound_to(&c.comparison);
    assert!(compose(&own, &c.comparison).is_ok());
    // Other material at the same commit: its own comparison refuses this material's return.
    let d = compared(&other_material, &pending, &[2, 1]);
    assert!(matches!(compose(&back, &d.comparison), Err(HnnError::Unadmitted { .. })));
    // A substituted field: compose takes no field (it reads the comparison's own), and a comparison on
    // another field refuses this field's return.
    let other_field = field.clone().with_exact_word();
    assert_ne!(other_field, field);
    let (_, faces) = pending.read(&other_field, &theta).unwrap();
    let against = pending.against(&theta, &faces, &[2, 1]).unwrap();
    let e = compare_phase(&other_field, &theta, &pending, &rest, against, &encoded(&field, &[2, 1])).unwrap();
    assert!(matches!(compose(&back, &e.comparison), Err(HnnError::Unadmitted { .. })));
}

/// **A loan prepares one comparison of its own handle and target, and only its resident stages it,
/// once** (G14 §4; Codex's 3454ad18, 4d880915). A loan minted for one target refuses to prepare
/// another; a comparison no loan prepared (the public `compare_phase`) issues no device return; parts of
/// the wrong length are refused; the deposit of a loan's comparison is staged by no other resident's
/// issuer, by its own resident's once, and a second staging of the same request is refused; a loan for an
/// issuer's unpublished preview stages nothing there. (A second
/// comparison from one loan does not compile: `ReturnCapability`'s `compile_fail,E0382` guard.)
#[test]
fn a_loan_prepares_one_comparison_and_only_its_resident_stages_it_once() {
    use crate::hnn::port::{Issuer, ReturnCapability, WordReturn};
    use crate::hnn::reference::{compare_phase, compose};
    use crate::hnn::WordOpening;
    use crate::hnn::field::ConstitutionRead;
    let reference = Reference::campaign_one();
    let field = chain();
    let mut a = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut a, None, &encoded(&field, &[1, 2, 0, 3, 1]))
        .unwrap();
    let phases = a.admitted()[0].clone();
    let (pending, _) = reference.refine(&mut a, &moment, &phases).unwrap();
    let ratio = a.pending_ratio(&pending).unwrap().clone();
    let theta = a.constitution().clone();
    let rest = WordOpening::Rest;
    let target = encoded(&field, &[1, 0]);
    let against = || {
        let (_, faces) = ratio.read(&field, &theta).unwrap();
        ratio.against(&theta, &faces, &[1, 0]).unwrap()
    };
    // A loan of another target prepares nothing.
    assert!(matches!(
        ReturnCapability::lent(pending, encoded(&field, &[2, 1]))
            .prepare(&field, &theta, &ratio, &rest, against(), &target),
        Err(HnnError::Unadmitted { .. })
    ));
    let phase = ReturnCapability::lent(pending, target.clone())
        .prepare(&field, &theta, &ratio, &rest, against(), &target)
        .unwrap();
    let (word, _) = ratio.read(&field, &theta).unwrap();
    let parts = word
        .pull_back(
            &phase.covector,
            theta.receiving_map(phases.ring()).unwrap(),
            &ratio.anchor()[phases.ring()],
            &phases,
        )
        .unwrap()
        .parts();
    // A comparison no loan prepared issues no device return.
    let public = compare_phase(&field, &theta, &ratio, &rest, against(), &target).unwrap();
    assert!(matches!(
        WordReturn::issued(parts.clone(), &public.comparison),
        Err(HnnError::Unadmitted { .. })
    ));
    let mut short = parts.clone();
    short.reads.pop();
    assert!(matches!(
        WordReturn::issued(short, &phase.comparison),
        Err(HnnError::Shape { .. })
    ));
    let back = WordReturn::issued(parts, &phase.comparison).unwrap();
    let (_, deposit) = compose(&back, &phase.comparison).unwrap();
    // An issuer no trusted backend was declared for stages nothing; a trusted one of another
    // occurrence refuses this request.
    assert!(matches!(
        Issuer::mounted().unwrap().stage(deposit.clone()),
        Err(HnnError::Unadmitted { .. })
    ));
    let declared = crate::hnn::port::TrustedBackend::declared("a test's declared backend");
    assert!(matches!(
        Issuer::trusted(&declared).unwrap().stage(deposit.clone()),
        Err(HnnError::ForeignDeposit { .. })
    ));
    // A loan for an unpublished preview of an issuer stages nothing there: its number is unissued.
    let mut fresh = Issuer::trusted(&declared).unwrap();
    let preview: crate::hnn::PendingId = fresh.next().unwrap();
    let previewed = ReturnCapability::lent(preview, target.clone())
        .prepare(&field, &theta, &ratio, &rest, against(), &target)
        .unwrap();
    let (word, _) = ratio.read(&field, &theta).unwrap();
    let preview_parts = word
        .pull_back(
            &previewed.covector,
            theta.receiving_map(phases.ring()).unwrap(),
            &ratio.anchor()[phases.ring()],
            &phases,
        )
        .unwrap()
        .parts();
    let preview_back = WordReturn::issued(preview_parts, &previewed.comparison).unwrap();
    let (_, preview_deposit) = compose(&preview_back, &previewed.comparison).unwrap();
    assert!(matches!(
        fresh.stage(preview_deposit),
        Err(HnnError::ForeignDeposit { .. })
    ));
    assert!(a.issuer_mut().stage(deposit.clone()).is_ok());
    assert!(matches!(
        a.issuer_mut().stage(deposit),
        Err(HnnError::ForeignDeposit { .. })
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

/// A port forwarding to the host reference that tries to omit what its operations owe (Codex's
/// 02fa2fa2): it takes the genuine refine and key-location returns apart and blanks their owed parts.
/// The only way to return them as the port's types is to issue them again, which refuses.
struct Forwarding(Reference);

impl ExecutionPort for Forwarding {
    type Resident = crate::hnn::reference::Resident;

    fn census(&self) -> crate::hnn::port::Census {
        self.0.census()
    }

    fn mount(&self, field: &crate::hnn::Field, current: &Current) -> Result<Self::Resident, HnnError> {
        self.0.mount(field, current)
    }

    fn read(
        &self,
        resident: &Self::Resident,
    ) -> Result<(crate::hnn::Field, Current, Vec<(Handle, u64)>), HnnError> {
        self.0.read(resident)
    }

    fn ingest(
        &self,
        resident: &mut Self::Resident,
        moment: Option<&crate::hnn::MomentId>,
        cells: &crate::hnn::Encoded,
    ) -> Result<(crate::hnn::MomentId, crate::hnn::port::IngestReturn), HnnError> {
        self.0.ingest(resident, moment, cells)
    }

    fn locate_keys(
        &self,
        resident: &mut Self::Resident,
        crib: &crate::hnn::Encoded,
        offset: usize,
    ) -> Result<crate::hnn::port::LocateKeysReturn, HnnError> {
        use crate::receiver::reception::Component;
        let mut blanked = self.0.locate_keys(resident, crib, offset)?.into_return();
        blanked.forward = Component::Absent("omitted");
        blanked.deposit = Component::Absent("omitted");
        blanked.order = Component::Absent("omitted");
        Ok(blanked
            .issued::<crate::hnn::port::LocateKeysOperation>()
            .map_err(crate::holon::HolonError::from)?)
    }

    fn refine(
        &self,
        resident: &mut Self::Resident,
        moment: &crate::hnn::MomentId,
        phases: &crate::hnn::ReceivingPhases,
    ) -> Result<(crate::hnn::PendingId, crate::hnn::port::RefineReturn), HnnError> {
        use crate::receiver::reception::Component;
        let (pending, genuine) = self.0.refine(resident, moment, phases)?;
        let mut blanked = genuine.into_return();
        blanked.forward = Component::Absent("omitted");
        blanked.order = Component::Absent("omitted");
        blanked.phases = Component::Absent("omitted");
        Ok((
            pending,
            blanked
                .issued::<crate::hnn::port::RefineOperation>()
                .map_err(crate::holon::HolonError::from)?,
        ))
    }

    fn compare_issued(
        &self,
        resident: &mut Self::Resident,
        pending: crate::hnn::PendingId,
        target: &crate::hnn::Encoded,
        capability: crate::hnn::port::ReturnCapability,
    ) -> Result<(crate::hnn::StagedId, crate::hnn::port::CompareReturn), HnnError> {
        self.0.compare_issued(resident, pending, target, capability)
    }

    fn deposit(
        &self,
        resident: &mut Self::Resident,
        staged: crate::hnn::StagedId,
    ) -> Result<crate::hnn::port::DepositReturn, HnnError> {
        self.0.deposit(resident, staged)
    }

    fn release(
        &self,
        resident: &mut Self::Resident,
        pending: &crate::hnn::PendingId,
        decision: &crate::receiver::release::DecisionRule,
    ) -> Result<crate::hnn::port::ReleaseReturnOf, HnnError> {
        self.0.release(resident, pending, decision)
    }

    fn close_aeon(
        &self,
        resident: &mut Self::Resident,
        admitted: &[crate::hnn::ReceivingPhases],
    ) -> Result<crate::hnn::port::CloseAeonReturn, HnnError> {
        self.0.close_aeon(resident, admitted)
    }

    fn discard(
        &self,
        resident: &mut Self::Resident,
        handle: Handle,
    ) -> Result<crate::hnn::port::DiscardReturn, HnnError> {
        self.0.discard(resident, handle)
    }
}

/// **A forwarding port cannot omit what refine and locate_keys owe** (G14 §7; Codex's 02fa2fa2): the
/// port's types are issued against each operation's fixed requirement, so the blanked refine is
/// refused at its faces and the blanked key location at its location, typed, while the genuine route
/// through the same forwarding port passes.
#[test]
fn a_forwarding_port_cannot_omit_what_its_operations_owe() {
    use crate::holon::HolonError;
    use crate::receiver::reception::{ReturnPart, ReturnRefusal};
    let field = chain();
    let port = Forwarding(Reference::campaign_one());
    let mut resident = port.mount(&field, &Current::at_rest(&field)).unwrap();
    let stream = [0, 1, 2, 3, 0, 2, 1, 3].repeat(8);
    let (moment, ingested) = port.ingest(&mut resident, None, &encoded(&field, &stream)).unwrap();
    assert!(ingested.forward.carry_out);
    let phases = resident.admitted()[0].clone();
    assert!(matches!(
        port.refine(&mut resident, &moment, &phases),
        Err(HnnError::Holon(HolonError::Return(ReturnRefusal::RequiredAbsent {
            part: ReturnPart::Forward,
            ..
        })))
    ));
    let admitted = resident.admitted().to_vec();
    port.close_aeon(&mut resident, &admitted).unwrap();
    let crib = &stream[ingested.forward.cells.saturating_sub(8)..ingested.forward.cells];
    assert!(matches!(
        port.locate_keys(&mut resident, &encoded(&field, crib), 1),
        Err(HnnError::Holon(HolonError::Return(ReturnRefusal::RequiredAbsent {
            part: ReturnPart::Forward,
            ..
        })))
    ));
    // The genuine host route through the same resident.
    let reference = Reference::campaign_one();
    let (_, refined) = reference.refine(&mut resident, &moment, &phases).unwrap();
    assert!(refined.forward.is_present() && refined.order.is_present() && refined.phases.is_present());
}

/// **A loan for one pending ratio never consumes another's** (G14 §4; Codex's 544127d0). A forwarding
/// port that receives the loan its `compare(A, target)` minted and passes it on with another pending
/// handle B of the same resident and the same target is refused before any slot is read or changed:
/// both slots stay open, and the Current and the material are untouched; each handle then compares
/// under its own loan.
#[test]
fn a_loan_for_one_pending_ratio_never_consumes_another() {
    use crate::hnn::port::ReturnCapability;
    let field = chain();
    let reference = Reference::campaign_one();
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[1, 2, 0, 3, 1]))
        .unwrap();
    let phases = resident.admitted()[0].clone();
    let (a, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let (b, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let target = encoded(&field, &[1, 0]);
    let (_, current, handles) = reference.read(&resident).unwrap();
    let material = resident.constitution().clone();
    // The forwarding route: A's loan, B's handle.
    assert!(matches!(
        reference.compare_issued(&mut resident, b, &target, ReturnCapability::lent(a, target.clone())),
        Err(HnnError::ForeignHandle { handle: Handle::Pending(h), .. }) if h == b
    ));
    let (_, current_after, handles_after) = reference.read(&resident).unwrap();
    assert_eq!((current_after, handles_after), (current, handles));
    assert_eq!(resident.constitution(), &material);
    assert!(reference.compare(&mut resident, b, &target).is_ok());
    assert!(reference.compare(&mut resident, a, &target).is_ok());
}
