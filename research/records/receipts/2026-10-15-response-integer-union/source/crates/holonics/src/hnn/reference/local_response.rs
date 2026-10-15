//! The local material response's publication and optional observation are distinct.
//!
//! A successor is formed only from the resident's own issued comparison and held current.
//! A same-target observation after publication is a diagnostic, not producing joint-move
//! evidence. Failure of that observation cannot undo or authorize a second material response.

mod strain;
mod mode_extension;
pub use mode_extension::{
    DeclarationReserve, ModeBirthGate, ModeBirthOutcome, ModeBirthReceipt, ModeBirthReturn,
};

use super::*;

pub(super) mod receiving_mesh_admission;

/// An aeon return whose first-law payload is explicit about its observation scope.
pub type AeonReturnOf<B> = crate::receiver::reception::ValidatedReturn<
    CloseAeonOperation,
    InteractionReturn<
        AeonBoundary<B>,
        Vec<(PendingId, Transpose)>,
        (),
        Vec<ReceivingPhases>,
        PortReceipt,
    >,
>;

pub type ObservedCloseAeonReturn = AeonReturnOf<crate::aeon::ObservedBalance>;

impl Reference {
    /// Apply the complete reached comparison once through the native local material law.
    /// Source/material/physical/resource refusal occurs before publication. An optional
    /// same-target observation is after publication and cannot make it retryable.
    pub fn respond_locally(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        law: &crate::hnn::constitution::response::LocalResponseLaw,
        audit: LocalResponseAuditRequest,
    ) -> Result<
        LocalResponseReturn<crate::hnn::constitution::response::ConstitutiveResponseReading>,
        HnnError,
    > {
        self.respond_locally_realized(resident, staged, law, audit,
            &mut crate::hnn::constitution::response::realization::HostLocalResponseArithmetic)
    }

    /// Same one-use local publication with explicitly placed prepared Gram arithmetic.
    /// Backend refusal leaves the issued comparison and whole Resident unchanged.
    pub fn respond_locally_realized(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        law: &crate::hnn::constitution::response::LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        arithmetic: &mut dyn crate::hnn::constitution::response::realization::LocalResponseArithmetic,
    ) -> Result<
        LocalResponseReturn<crate::hnn::constitution::response::ConstitutiveResponseReading>,
        HnnError,
    > {
        Ok(self
            .prepare_local_response_realized(resident, staged, law, arithmetic)?
            .commit(audit))
    }

    pub(super) fn prepare_local_response_realized<'r>(
        &self,
        resident: &'r mut Resident,
        staged: StagedId,
        law: &crate::hnn::constitution::response::LocalResponseLaw,
        arithmetic: &mut dyn crate::hnn::constitution::response::realization::LocalResponseArithmetic,
    ) -> Result<
        PreparedLocalResponsePublication<
            'r,
            crate::hnn::constitution::response::ConstitutiveResponseReading,
        >,
        HnnError,
    > {
        let prepared = PreparedLocalResponsePublication::prepare_with(
            resident,
            staged,
            |theta, deposit, retained, _issuer, held| {
                let (next, reading) = theta
                    .respond_locally_realized(deposit, retained, held, law, None, arithmetic)?;
                receiving_mesh_admission::admit(
                    held.field(),
                    theta,
                    &next,
                    deposit,
                    retained,
                    &reading,
                )?;
                Ok((next, reading))
            },
        )?;
        prepared.admit_standing(self)
    }

    /// Close the ordinary physical aeon while retaining any missing code attribution.
    /// The collapse, carried current, separator checks and native receipt are unchanged.
    pub fn close_aeon_observed(
        &self,
        resident: &mut Resident,
        admitted: &[ReceivingPhases],
    ) -> Result<ObservedCloseAeonReturn, HnnError> {
        self.close_aeon_with(
            resident,
            admitted,
            |ledger| Ok(ledger.close_observed()),
            |balance, literal| balance.against_literal(literal),
        )
    }
}

/// Whether to attempt a same-target observation after the material response is published.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalResponseAuditRequest {
    NotRequested,
    SameTarget,
}

/// Work actually observed by the optional audit. Missing arithmetic metering is explicit.
/// A protocol attempt is not an arithmetic operation or a fabricated zero-cost observation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalResponseAuditWork {
    pub same_target_attempts: u64,
    pub workspace_bits: Option<u64>,
    pub products: Option<usize>,
}

/// The audit is returned inside the completed material response, including on failure.
/// `Completed` contains an actual read at the published successor. It is not a certificate
/// of descent, a global joint-move inequality, or a storage-growth bound.
#[derive(Debug)]
pub enum LocalResponseAudit {
    NotRequested,
    Deferred {
        reason: HnnError,
        attempted_work: LocalResponseAuditWork,
    },
    Completed {
        actual_reading: ArrivedReading,
        attempted_work: LocalResponseAuditWork,
    },
}

/// One completed material publication, followed by its optional observation.
/// The native numerical owner supplies `R`; this wrapper mints no certified-step evidence.
#[derive(Debug)]
pub struct LocalResponseReturn<R> {
    pub response: R,
    pub audit: LocalResponseAudit,
}

/// The held state of the actual resident, minted only inside reference admission.
/// Numerical response code may read it but cannot supply an arbitrary `EndChange`.
pub(crate) struct NativeHeldContext<'r> {
    field: &'r Field,
    current: &'r Current,
    carry: Option<&'r ReceptionCarry>,
    opening: WordOpening,
}

impl<'r> NativeHeldContext<'r> {
    pub(super) fn admitted(resident: &'r Resident) -> Self {
        Self {
            field: &resident.field,
            current: &resident.current,
            carry: resident.carried.as_ref(),
            opening: resident.reception_opening(),
        }
    }

    pub(crate) fn field(&self) -> &Field {
        self.field
    }
    pub(crate) fn current(&self) -> &Current {
        self.current
    }
    pub(crate) fn carry(&self) -> Option<&ReceptionCarry> {
        self.carry
    }
    pub(crate) fn opening(&self) -> &WordOpening {
        &self.opening
    }
}

/// One crate-owned numerical successor behind the actual exclusive Resident borrow.
/// The former is private to reference; callers cannot supply material or a producing return.
#[must_use = "a prepared local response publishes only when committed"]
pub(super) struct PreparedLocalResponsePublication<'r, R> {
    owner: &'r mut Resident,
    staged: StagedId,
    next: Constitution,
    response: R,
    charts: Charts,
    tally: ChartTally,
    before_ledger: EnclosedLedger,
    missing_ledger: EnclosedLedger,
    deposited: Duration,
}

impl<'r, R> PreparedLocalResponsePublication<'r, R> {
    pub(super) fn prepare_with(
        resident: &'r mut Resident,
        staged: StagedId,
        form: impl FnOnce(
            &Constitution,
            &Deposit,
            &BTreeSet<Locus>,
            &Issuer,
            &NativeHeldContext<'_>,
        ) -> Result<(Constitution, R), HnnError>,
    ) -> Result<Self, HnnError> {
        let super::mutual::AdmittedDeposit { slot, arrived } =
            super::mutual::admit_staged_deposit(resident, staged)?;
        if resident.recording.is_some()
            || arrived.comparison.is_paired()
            || resident.receiving_chart.is_some()
        {
            return Err(HnnError::Unadmitted {
                reason: "the first local material response consumes an ordinary unrecorded whole comparison",
            });
        }
        if !slot.deposit.produced_on(&resident.constitution) {
            return Err(HnnError::ForeignDeposit {
                commit: slot.deposit.commit(),
            });
        }
        if slot.deposit.cut() != Some(resident.issuer.occurrence()) {
            return Err(HnnError::ForeignDeposit {
                commit: slot.deposit.commit(),
            });
        }
        let witness = slot
            .deposit
            .comparison_witness()
            .ok_or(HnnError::Unadmitted {
                reason: "a local material response consumes its immutable issued comparison",
            })?;
        let present = ComparisonProvenance {
            occurrence: Some(resident.issuer.occurrence()),
            commit: resident.constitution.commit(),
        };
        crate::receiver::reception::comparison::check_witnessed_publication(witness, &present, &())
            .map_err(|reason| HnnError::Unadmitted { reason })?;
        let _prepare_cost = crate::hnn::constitution::migration_profile::Span::begin("publication.prepare", None);
        let start = Instant::now();
        let held = NativeHeldContext::admitted(resident);
        let retained = resident.retention();
        let form_cost = crate::hnn::constitution::migration_profile::Span::begin("publication.form", None);
        let (next, response) = form(
            &resident.constitution,
            &slot.deposit,
            &retained,
            &resident.issuer,
            &held,
        )?;
        drop(form_cost);
        let coherence_cost = crate::hnn::constitution::migration_profile::Span::begin("publication.coherence", None);
        if resident.constitution.commit().checked_add(1) != Some(next.commit()) {
            return Err(HnnError::Unadmitted {
                reason: "one local response publishes exactly the next material commit",
            });
        }
        if next.budget() != resident.constitution.budget() {
            return Err(HnnError::Unadmitted {
                reason: "a local response preserves the actual declared material budget",
            });
        }
        let bits = next.bits_within(&retained);
        if bits > next.budget() {
            let before: BTreeMap<_, _> =
                resident.constitution.bits_by_locus().into_iter().collect();
            let mut growth: Vec<_> = next
                .bits_by_locus()
                .into_iter()
                .filter_map(|(locus, bits)| {
                    let old = before.get(&locus).copied().unwrap_or(0);
                    (retained.contains(&locus) && bits > old).then_some((bits - old, locus))
                })
                .collect();
            growth.sort_by(|a, b| b.0.cmp(&a.0));
            return Err(HnnError::ConstitutionBudget {
                bits,
                budget: next.budget(),
                commit: next.commit(),
                loci: growth.into_iter().map(|(_, locus)| locus).collect(),
            });
        }
        // One physical coherence preparation, with no target/candidate score read.
        resident.field.holarchy(&next)?;
        let mut charts = resident.charts.clone();
        let operands = Operands::at_cut_charted(held.field(), &next, held.current(), &mut charts)?;
        if let WordOpening::Received { carry, absorption } = held.opening() {
            if *absorption != Absorption::Nothing {
                return Err(HnnError::Unadmitted {
                    reason: "the native held response opens its actual unabsorbed continuation",
                });
            }
            PowerForm::read(held.field(), &next, held.current())?.opening(held.field(), carry)?;
        }
        let mut tally = resident.tally.clone();
        tally.read(&operands.charts());
        let before_ledger = resident.ledger.clone();
        let mut missing_ledger = before_ledger.clone();
        // Every fallible ledger admission is also before material publication.
        missing_ledger.deposit_optional(None)?;
        drop(coherence_cost);
        Ok(Self {
            owner: resident,
            staged,
            next,
            response,
            charts,
            tally,
            before_ledger,
            missing_ledger,
            deposited: start.elapsed(),
        })
    }

    /// Publish once, consume authority, then optionally observe that published successor.
    /// Any audit error remains inside this successful material response.
    pub(super) fn commit(self, request: LocalResponseAuditRequest) -> LocalResponseReturn<R> {
        let _commit_cost = crate::hnn::constitution::migration_profile::Span::begin("publication.commit", None);
        let Self {
            owner,
            staged,
            next,
            response,
            charts,
            tally,
            before_ledger,
            missing_ledger,
            deposited,
        } = self;
        owner.staged.remove(&staged);
        owner.constitution = next;
        owner.prepared_recorded.invalidate();
        owner.charts = charts;
        owner.tally = tally;
        owner.ledger = missing_ledger;
        owner.forget_kept_reads();
        owner.wall.deposited += deposited;
        let audit = match request {
            LocalResponseAuditRequest::NotRequested => LocalResponseAudit::NotRequested,
            LocalResponseAuditRequest::SameTarget => {
                let work = LocalResponseAuditWork {
                    same_target_attempts: 1,
                    workspace_bits: None,
                    products: None,
                };
                let start = Instant::now();
                let mut charts = owner.charts.clone();
                let read = (|| {
                    #[cfg(test)]
                    refuse_test_audit(owner.occurrence())?;
                    owner.arrived.as_ref().ok_or(HnnError::Unadmitted {
                        reason: "the actual arrived comparison for the published material audit",
                    })?.reread(&owner.field, &owner.constitution, &mut charts)
                })();
                owner.wall.reread += start.elapsed();
                match read {
                    Err(reason) => LocalResponseAudit::Deferred {
                        reason,
                        attempted_work: work,
                    },
                    Ok(Reread { reading, readings }) => {
                        let mut ledger = before_ledger;
                        match ledger.deposit(reading.code.clone()) {
                            Err(reason) => LocalResponseAudit::Deferred {
                                reason: reason.into(),
                                attempted_work: work,
                            },
                            Ok(()) => {
                                owner.charts = charts;
                                owner.tally.read(&readings);
                                owner.ledger = ledger;
                                LocalResponseAudit::Completed {
                                    actual_reading: reading,
                                    attempted_work: work,
                                }
                            }
                        }
                    }
                }
            }
        };
        LocalResponseReturn { response, audit }
    }
}

#[cfg(test)]
thread_local! {
    static AUDIT_FAULT: std::cell::Cell<Option<Occurrence>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
fn refuse_test_audit(occurrence: Occurrence) -> Result<(), HnnError> {
    if AUDIT_FAULT.with(|fault| fault.get()) == Some(occurrence) {
        return Err(HnnError::Realization {
            what: "injected post-publication same-target audit refusal",
        });
    }
    Ok(())
}

#[cfg(test)]
mod local_response_tests {
    use super::*;
    use crate::ratio::rat;
    use crate::hnn::constitution::ContinuingState;
    use crate::hnn::tests::{learning::chain, support::encoded};

    fn publish_native(
        reference: &Reference,
        resident: &mut Resident,
        staged: StagedId,
        audit: LocalResponseAuditRequest,
    ) -> Result<
        LocalResponseReturn<crate::hnn::constitution::response::ConstitutiveResponseReading>,
        HnnError,
    > {
        // Unit mobility and squared excursion are explicit material-chart declarations
        // for this native control, independent of its grain or source cell count.
        let law = crate::hnn::constitution::response::LocalResponseLaw::new(Rat::one(), Rat::one())
            .unwrap();
        reference.respond_locally(resident, staged, &law, audit)
    }

    fn staged_fixture() -> (Reference, Resident, MomentId, ReceivingPhases, StagedId) {
        let field = chain();
        let reference = Reference::new(16, 1 << 40);
        let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
        let (moment, _) = reference
            .ingest(&mut resident, None, &encoded(&field, &[0, 2, 0]))
            .unwrap();
        let phases = ReceivingPhases::declare(
            &field,
            resident.constitution(),
            resident.current(),
            &field.receivers()[0],
        )
        .unwrap();
        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let (staged, _) = reference
            .compare(&mut resident, pending, &encoded(&field, &[2, 3]))
            .unwrap();
        (reference, resident, moment, phases, staged)
    }

    #[test]
    fn realized_local_gram_is_consumed_by_consecutive_material_publications() {
        use crate::hnn::constitution::response::realization::{
            HostLocalResponseArithmetic, LocalResponseArithmetic,
        };
        #[derive(Default)]
        struct Observed { operands: Vec<(Vec<Vec<Rat>>, Vec<Vec<Rat>>)> }
        impl LocalResponseArithmetic for Observed {
            fn gram(&mut self, d: &[Vec<Rat>], m: &[Vec<Rat>]) -> Result<Rat,HnnError> {
                self.operands.push((d.to_vec(),m.to_vec()));
                HostLocalResponseArithmetic.gram(d,m)
            }
        }
        let (reference,mut a,am,ap,mut astaged)=staged_fixture();
        let (_,mut b,bm,bp,mut bstaged)=staged_fixture();
        let law=crate::hnn::constitution::response::LocalResponseLaw::new(Rat::one(),Rat::one()).unwrap();
        let mut observed=Observed::default();
        for pass in 0..2 {
            let expected=reference.respond_locally(&mut a,astaged,&law,LocalResponseAuditRequest::NotRequested).unwrap();
            let actual=reference.respond_locally_realized(&mut b,bstaged,&law,LocalResponseAuditRequest::NotRequested,&mut observed).unwrap();
            assert_eq!(actual.response,expected.response);
            assert_eq!(a.constitution,b.constitution);
            assert_eq!(a.carried,b.carried);
            if pass==0 {
                let (p,_)=reference.refine(&mut a,&am,&ap).unwrap();
                let (q,_)=reference.refine(&mut b,&bm,&bp).unwrap();
                let target=encoded(a.field(),&[0,1]);
                astaged=reference.compare(&mut a,p,&target).unwrap().0;
                bstaged=reference.compare(&mut b,q,&target).unwrap().0;
            }
        }
        assert!(observed.operands.len()>=2);
        assert!(observed.operands.windows(2).any(|w|w[0]!=w[1]),
            "the backend consumes contemporary prepared operands rather than a frozen publication");
    }

    #[test]
    fn native_map_start_requires_its_actual_mesh_reading_before_any_resident_write() {
        for fault in 0..4 {
            let (reference, mut resident, _, _, staged) = staged_fixture();
            let before = format!("{resident:?}");
            let handles = reference.read(&resident).unwrap();
            let law = crate::hnn::constitution::response::LocalResponseLaw::new(
                Rat::one(), Rat::one()).unwrap();
            let result = PreparedLocalResponsePublication::prepare_with(
                &mut resident, staged, |theta, deposit, retained, _issuer, held| {
                    let (next, mut read) = theta.respond_locally_realized(
                        deposit, retained, held, &law, None,
                        &mut crate::hnn::constitution::response::realization::HostLocalResponseArithmetic)?;
                    assert!(!read.map_precision_started.is_empty());
                    match fault {
                        0 => read.map_precision_started.clear(),
                        1 => read.map_precision_started[0].1 =
                            read.map_precision_started[0].1.finer(1).unwrap(),
                        2 => read.map_precision_started.push(read.map_precision_started[0]),
                        _ => read.map_precision_started[0].0 = held.field().rings().len(),
                    }
                    receiving_mesh_admission::admit(
                        held.field(), theta, &next, deposit, retained, &read)?;
                    Ok((next, read))
                });
            assert!(result.is_err());
            drop(result);
            assert_eq!(format!("{resident:?}"), before);
            assert_eq!(reference.read(&resident).unwrap(), handles);
            assert!(resident.staged.contains_key(&staged));
            reference.respond_locally(&mut resident, staged, &law,
                LocalResponseAuditRequest::NotRequested).unwrap();
            assert!(resident.constitution().receiving_precision_mesh(2).is_some());
        }
    }

    #[test]
    fn realized_local_gram_refusal_keeps_the_original_comparison_retryable() {
        use crate::hnn::constitution::response::realization::LocalResponseArithmetic;
        struct Refused;
        impl LocalResponseArithmetic for Refused {
            fn gram(&mut self,_:&[Vec<Rat>],_:&[Vec<Rat>])->Result<Rat,HnnError> {
                Err(HnnError::Realization {what:"injected exact arithmetic device refusal"})
            }
        }
        let (reference,mut resident,_,_,staged)=staged_fixture();
        let before=(resident.constitution.clone(),resident.current.clone(),resident.carried.clone(),
            resident.charts.clone(),resident.ledger.clone());
        let law=crate::hnn::constitution::response::LocalResponseLaw::new(Rat::one(),Rat::one()).unwrap();
        assert!(reference.respond_locally_realized(&mut resident,staged,&law,
            LocalResponseAuditRequest::NotRequested,&mut Refused).is_err());
        assert_eq!((resident.constitution.clone(),resident.current.clone(),resident.carried.clone(),
            resident.charts.clone(),resident.ledger.clone()),before);
        assert!(resident.staged.contains_key(&staged));
        reference.respond_locally(&mut resident,staged,&law,LocalResponseAuditRequest::NotRequested).unwrap();
        assert_eq!(resident.constitution.commit(),before.0.commit()+1);
    }

    #[test]
    fn refused_preparation_keeps_material_current_authority_and_observation() {
        let (_, mut resident, _, _, staged) = staged_fixture();
        let before = (
            resident.constitution.clone(),
            resident.current.clone(),
            resident.carried.clone(),
            resident.charts.clone(),
            resident.ledger.clone(),
        );
        let result = PreparedLocalResponsePublication::<()>::prepare_with(
            &mut resident,
            staged,
            |_, _, _, _, _| {
                Err(HnnError::Realization {
                    what: "injected numerical preparation refusal",
                })
            },
        );
        assert!(result.is_err());
        assert_eq!(
            (
                resident.constitution.clone(),
                resident.current.clone(),
                resident.carried.clone(),
                resident.charts.clone(),
                resident.ledger.clone()
            ),
            before
        );
        assert!(resident.staged.contains_key(&staged));
    }

    #[test]
    fn post_publication_audit_failure_is_completed_once_and_changes_a_later_read() {
        let (reference, mut resident, moment, phases, staged) = staged_fixture();
        let (_, mut withheld, withheld_moment, withheld_phases, withheld_staged) = staged_fixture();
        let before = resident.constitution.clone();
        let source = resident.moment(&moment).cloned();
        let carry = resident.carried.clone();
        AUDIT_FAULT.with(|fault| fault.set(Some(resident.occurrence())));
        let returned = publish_native(
            &reference,
            &mut resident,
            staged,
            LocalResponseAuditRequest::SameTarget,
        )
        .unwrap();
        AUDIT_FAULT.with(|fault| fault.set(None));
        assert!(matches!(
            returned.audit,
            LocalResponseAudit::Deferred {
                attempted_work: LocalResponseAuditWork {
                    same_target_attempts: 1,
                    workspace_bits: None,
                    products: None
                },
                ..
            }
        ));
        assert_eq!(resident.constitution.commit(), before.commit() + 1);
        assert_ne!(resident.constitution, before);
        assert_eq!(resident.moment(&moment).cloned(), source);
        assert_eq!(resident.carried, carry);
        assert!(resident.ledger.complete_balance().is_none());
        assert_eq!(resident.ledger.observed_balance().missing_depositions(), 1);
        assert!(matches!(
            resident.ledger.observed_balance().observation(),
            crate::aeon::CodeObservation::Unread { .. }
        ));
        let material = resident.constitution.clone();
        let ledger = resident.ledger.clone();
        assert!(matches!(
            publish_native(
                &reference,
                &mut resident,
                staged,
                LocalResponseAuditRequest::SameTarget
            ),
            Err(HnnError::UnknownHandle { .. })
        ));
        assert_eq!(resident.constitution, material);
        assert_eq!(resident.ledger, ledger);
        reference
            .discard(&mut withheld, Handle::Staged(withheld_staged))
            .unwrap();
        let (later, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let (unchanged, _) = reference
            .refine(&mut withheld, &withheld_moment, &withheld_phases)
            .unwrap();
        let actual_later = encoded(resident.field(), &[0, 1]);
        let (_, later) = reference
            .compare(&mut resident, later, &actual_later)
            .unwrap();
        let (_, unchanged) = reference
            .compare(&mut withheld, unchanged, &actual_later)
            .unwrap();
        assert_ne!(
            later.forward, unchanged.forward,
            "the actual published material must change a later whole receiving observation"
        );
    }

    #[test]
    fn completed_audit_books_only_the_actual_published_successor_reading() {
        let (reference, mut resident, _, _, staged) = staged_fixture();
        let returned = publish_native(
            &reference,
            &mut resident,
            staged,
            LocalResponseAuditRequest::SameTarget,
        )
        .unwrap();
        let LocalResponseAudit::Completed {
            actual_reading,
            attempted_work,
        } = returned.audit
        else {
            panic!("the actual same-target read must complete on this control");
        };
        assert_eq!(attempted_work.same_target_attempts, 1);
        assert_eq!(
            resident.ledger.balance().closing.as_ref(),
            Some(&actual_reading.code)
        );
        assert_eq!(resident.ledger.balance().depositions, 1);
        assert!(!resident.staged.contains_key(&staged));
    }

    #[test]
    fn changed_current_storage_with_attained_momentum_publishes_and_runs_the_next_word() {
        let (reference, mut resident, moment, phases, first) = staged_fixture();
        reference
            .discard(&mut resident, Handle::Staged(first))
            .unwrap();
        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let carried = resident
            .carried
            .clone()
            .expect("the actual producing Word's carry");
        let contact = carried
            .momenta
            .iter()
            .position(|p| p.iter().any(|x| !x.is_zero()))
            .expect("this control must attain a nonzero canonical momentum");
        // A controlled material declaration changes C while preserving the actual
        // attained source/current/canonical carry. This is an antecedent fixture,
        // not a claim that an authored material setter learned anything.
        let storage =
            ConstitutionRead::contact_storage(resident.constitution(), contact).scaled(&rat(2, 1));
        let stiffness =
            ConstitutionRead::contact_stiffness(resident.constitution(), contact).clone();
        let dissipation =
            ConstitutionRead::contact_dissipation(resident.constitution(), contact).clone();
        resident.constitution = resident
            .constitution
            .clone()
            .with_channel(contact, storage, stiffness, dissipation)
            .unwrap();
        resident.forget_kept_reads();
        resident.ledger.deposit_optional(None).unwrap();
        let factor = ConstitutionRead::contact_storage(resident.constitution(), contact);
        let c = factor.multiply(&factor.transpose().unwrap()).unwrap();
        assert_ne!(
            c.apply(&carried.change.states[contact][1]).unwrap(),
            carried.momenta[contact],
            "stored w must differ from the CURRENT material's actual held rate"
        );
        let point = PowerForm::read(
            resident.field(),
            resident.constitution(),
            resident.current(),
        )
        .unwrap()
        .opening(resident.field(), &carried)
        .unwrap();
        assert_eq!(
            c.apply(&point.states[contact][1]).unwrap(),
            carried.momenta[contact]
        );
        let target = encoded(resident.field(), &[2, 3]);
        let (staged, _) = reference.compare(&mut resident, pending, &target).unwrap();
        assert_eq!(
            resident.carried.as_ref(),
            Some(&carried),
            "comparison must leave the deferred actual carry held"
        );
        let returned = publish_native(
            &reference,
            &mut resident,
            staged,
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
        assert!(matches!(returned.audit, LocalResponseAudit::NotRequested));
        assert_eq!(resident.carried.as_ref(), Some(&carried));
        let before = resident.constitution.commit();
        assert!(matches!(
            publish_native(
                &reference,
                &mut resident,
                staged,
                LocalResponseAuditRequest::SameTarget
            ),
            Err(HnnError::UnknownHandle { .. })
        ));
        assert_eq!(resident.constitution.commit(), before);
        let (_, next) = reference.refine(&mut resident, &moment, &phases).unwrap();
        assert!(!next.forward.present().unwrap().faces.is_empty());
        assert!(resident.carried.as_ref().unwrap().ticks > carried.ticks);
    }

    #[test]
    fn an_unread_published_successor_restores_cold_and_closes_with_its_gap() {
        let (reference, mut live, old_moment, _, staged) = staged_fixture();
        let field = live.field.clone();
        let returned = publish_native(
            &reference,
            &mut live,
            staged,
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
        assert!(matches!(returned.audit, LocalResponseAudit::NotRequested));
        let saved = live.continuing_state(field.sources()[0]).unwrap();
        assert!(saved.passage().unwrap().starts_with("resident-passage 7\n"));
        let serialized = ContinuingState::from_text(&saved.to_text()).unwrap();
        let mut cold = reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                Constitution::initial(&field, 1 << 40).unwrap(),
                &serialized,
            )
            .unwrap();
        assert_eq!(
            cold.continuing_state(field.sources()[0]).unwrap(),
            serialized
        );
        assert_eq!(cold.constitution, live.constitution);
        assert_eq!(cold.current, live.current);
        assert_eq!(cold.carried, live.carried);
        assert_eq!(
            cold.ledger.observed_balance(),
            live.ledger.observed_balance()
        );
        assert_eq!(cold.ledger, live.ledger);
        let cold_moment = cold.moments().next().unwrap();
        assert!(matches!(
            reference.ingest(&mut cold, Some(&old_moment), &encoded(&field, &[0])),
            Err(HnnError::ForeignHandle { .. })
        ));
        let extent: usize = field
            .rings()
            .iter()
            .map(|ring| ring.period() as usize)
            .product();
        let arrival = encoded(&field, &vec![0; extent]);
        let (_, a) = reference
            .ingest(&mut live, Some(&old_moment), &arrival)
            .unwrap();
        let (_, b) = reference
            .ingest(&mut cold, Some(&cold_moment), &arrival)
            .unwrap();
        assert!(a.forward.carry_out && b.forward.carry_out);
        assert_eq!(a.forward, b.forward);
        let admitted = live.admitted().to_vec();
        let a = reference.close_aeon_observed(&mut live, &admitted).unwrap();
        let b = reference.close_aeon_observed(&mut cold, &admitted).unwrap();
        let a = a.forward.present().unwrap();
        let b = b.forward.present().unwrap();
        assert_eq!(a.first_law, b.first_law);
        assert!(a.first_law.complete().is_none());
        assert_eq!(a.first_law.missing_depositions(), 1);
        assert_eq!(a.collapse, b.collapse);
        assert_eq!(live.constitution, cold.constitution);
        assert_eq!(live.current, cold.current);
        assert_eq!(live.carried, cold.carried);
        assert_eq!(
            live.continuing_state(field.sources()[0]).unwrap(),
            cold.continuing_state(field.sources()[0]).unwrap()
        );
        let phases = live.admitted()[0].clone();
        let (a, _) = reference.refine(&mut live, &old_moment, &phases).unwrap();
        let (b, _) = reference.refine(&mut cold, &cold_moment, &phases).unwrap();
        let actual_later = encoded(&field, &[0, 1]);
        let (_, a) = reference.compare(&mut live, a, &actual_later).unwrap();
        let (_, b) = reference.compare(&mut cold, b, &actual_later).unwrap();
        assert_eq!(a.forward, b.forward);
        assert_eq!(
            live.ledger.observed_balance(),
            cold.ledger.observed_balance()
        );
        assert!(live.ledger.observed_balance().unattributed().is_some());
        let last = saved.passage().unwrap();
        let invalid = saved.clone().with_passage(Some(
            last.replace("code-observation unread", "code-observation read"),
        ));
        assert!(
            reference
                .mount_continued(
                    &field,
                    &Current::at_rest(&field),
                    Constitution::initial(&field, 1 << 40).unwrap(),
                    &invalid
                )
                .is_err()
        );
    }
}
