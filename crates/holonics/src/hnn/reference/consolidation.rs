//! An actual contact interval and its single ordinary publication owner.
//! The original Word is borrowed before its adjoint consumes it. Its existing
//! primal coordinates are reduced to bounded work readings, never replayed.

use super::*;
use crate::hnn::constitution::consolidation::AttainedContact;
use crate::hnn::constitution::response::{LocalConsolidationInput, LocalResponseLaw};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsolidationContact {
    pub(super) contact: usize,
    rings: [usize; 2],
    declared_priors: [u32; 2],
}

#[derive(Clone, Debug)]
pub(super) struct ConsolidationWitness {
    declaration: ConsolidationContact,
    provenance: ComparisonProvenance,
    current: Current,
    address: crate::hnn::receiving::ActiveAddress,
    moments: BTreeMap<MomentId, SourceMoment>,
    carried: Option<ReceptionCarry>,
    clocks: [u64; 2],
    input: LocalConsolidationInput,
    bits: u64,
}

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

impl Reference {
    /// Declare the two actual receiving loci at the ends of one registered Field
    /// contact. No effort, observation, material endpoint or driving wave is supplied.
    pub fn with_consolidation_contact(
        mut self,
        field: &Field,
        contact: usize,
        source: usize,
        sink: usize,
    ) -> Result<Self, HnnError> {
        let Some(geometry) = field.contacts().get(contact) else {
            return refuse("a consolidation contact is registered in the actual Field");
        };
        let ends = geometry.ends();
        if source == sink || !((source, sink) == ends || (sink, source) == ends) {
            return refuse("consolidation names the two distinct ends of its actual contact");
        }
        let prior = |ring| {
            field
                .receivers()
                .iter()
                .find(|r| r.ring == ring)
                .map(|r| r.receiving_prior)
                .ok_or(HnnError::MissingReceivingMap { ring })
        };
        self.consolidation = Some(ConsolidationContact {
            contact,
            rings: [source, sink],
            declared_priors: [prior(source)?, prior(sink)?],
        });
        Ok(self)
    }

    /// Consume the original comparison once. An unavailable confidence effort or
    /// inadmissible transfer holds that policy and leaves ordinary learning active.
    /// A foreign/late/resource refusal publishes neither material nor a ledger update.
    pub fn respond_locally_consolidating(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
    ) -> Result<
        LocalResponseReturn<crate::hnn::constitution::response::ConstitutiveResponseReading>,
        HnnError,
    > {
        let slot = resident
            .staged
            .get(&staged)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Staged(staged),
            })?;
        let witness = slot.consolidation.as_ref().ok_or(HnnError::Unadmitted {
            reason: "consolidation consumes its original issued contact interval",
        })?;
        witness.admit(self, resident)?;
        let input = witness.input.clone();
        let metadata_bits = witness.bits;
        let metadata_budget = self.budget;
        let prepared = super::local_response::PreparedLocalResponsePublication::prepare_with(
            resident,
            staged,
            |theta, deposit, retained, _issuer, held| {
                let (next, reading) = theta.respond_locally_with_consolidation(
                    deposit,
                    retained,
                    held,
                    law,
                    Some(&input),
                )?;
                let policy_bits = match &reading.consolidation {
                    Some(
                        crate::hnn::constitution::response::LocalConsolidationReading::Prepared(r),
                    ) => r.work.reading_ratio_bits,
                    Some(crate::hnn::constitution::response::LocalConsolidationReading::Held {
                        work,
                        ..
                    }) => work.reading_ratio_bits,
                    None => 0,
                };
                if metadata_bits
                    .checked_add(policy_bits)
                    .ok_or(HnnError::CountOverflow)?
                    > metadata_budget
                {
                    return refuse(
                        "consolidation controller and returned readings exceed their declared bit budget",
                    );
                }
                Ok((next, reading))
            },
        )?;
        Ok(prepared.commit(audit))
    }
}

impl ConsolidationWitness {
    pub(super) fn capture(
        resident: &Resident,
        declaration: ConsolidationContact,
        contact: Option<AttainedContact>,
    ) -> Result<Self, HnnError> {
        let priors: Vec<_> = declaration
            .rings
            .iter()
            .enumerate()
            .map(|(end, &ring)| {
                resident
                    .constitution
                    .receiving_law(ring)
                    .and_then(|law| law.receiving_prior())
                    // The registered Field's actual fixed prior remains defined even
                    // if this receiving law is released/unavailable. The numerical
                    // owner holds that scope before using any missing law.
                    .unwrap_or(declaration.declared_priors[end])
            })
            .collect();
        let input = LocalConsolidationInput {
            rings: declaration.rings,
            prior_scales: [priors[0], priors[1]],
            // A missing original effort is unavailable, not an authored positive
            // pressure. The numerical owner returns its typed Held in this case.
            effort: [None, None],
            contact,
        };
        let ratio_bits = input.contact.as_ref().map_or(0, |c| {
            c.outgoing_energy
                .iter()
                .chain([
                    &c.source_work,
                    &c.sink_work,
                    &c.heat,
                    &c.solve_defect,
                    &c.split_defect,
                ])
                .map(|q| q.numer().bits() + q.denom().bits())
                .sum::<u64>()
        });
        let bits = ratio_bits
            + resident
                .current
                .lift()
                .iter()
                .map(|n| n.bits() + 1)
                .sum::<u64>()
            + resident.address.bits(resident.field.alphabet())
            + resident
                .moments
                .values()
                .map(SourceMoment::dense_bits)
                .sum::<u64>()
            + resident.carried.as_ref().map_or(0, carry_bits)
            + u64::from(usize::BITS) * (declaration.rings.len() as u64 + 1)
            + u64::from(u32::BITS) * priors.len() as u64
            + u64::from(u64::BITS) * declaration.rings.len() as u64;
        Ok(Self {
            declaration,
            provenance: ComparisonProvenance {
                occurrence: Some(resident.issuer.occurrence()),
                commit: resident.constitution.commit(),
            },
            current: resident.current.clone(),
            address: resident.address.clone(),
            moments: resident.moments.clone(),
            carried: resident.carried.clone(),
            clocks: declaration
                .rings
                .map(|g| resident.constitution.clock(Locus::ReceivingMap(g))),
            input,
            bits,
        })
    }

    pub(super) fn bits(&self) -> u64 {
        self.bits
    }

    fn admit(&self, reference: &Reference, resident: &Resident) -> Result<(), HnnError> {
        let present = ComparisonProvenance {
            occurrence: Some(resident.issuer.occurrence()),
            commit: resident.constitution.commit(),
        };
        if reference.consolidation != Some(self.declaration)
            || self.provenance != present
            || self.current != resident.current
            || self.address != resident.address
            || self.moments != resident.moments
            || self.carried != resident.carried
            || self.clocks
                != self
                    .declaration
                    .rings
                    .map(|g| resident.constitution.clock(Locus::ReceivingMap(g)))
        {
            return refuse(
                "a consolidation interval retains its actual issuer, material, source, current, carry and clocks",
            );
        }
        if self.bits > reference.budget {
            return refuse("a consolidation interval exceeds the declared controller bit budget");
        }
        Ok(())
    }
}

/// Read the actual kept primal interval once. No solve or transit is rerun.
/// The next junction's input is the preceding transit's attained carried beta.
pub(super) fn read_contact_interval(
    word: &crate::hnn::word::Word<'_>,
    declaration: ConsolidationContact,
) -> Result<Option<AttainedContact>, HnnError> {
    let Some(contact) = word.operands().contacts().get(declaration.contact) else {
        return refuse("a contact interval uses the producing Word's registered operands");
    };
    let (from, to) = contact.ends();
    if !((from, to) == (declaration.rings[0], declaration.rings[1])
        || (to, from) == (declaration.rings[0], declaration.rings[1]))
    {
        return refuse("a contact interval keeps the registered orientation");
    }
    let (c, k, d) = contact.forms();
    let nonzero = |m: &ExactRatMatrix| {
        (0..m.rows()).any(|r| (0..m.columns()).any(|s| !m.get(r, s).expect("in range").is_zero()))
    };
    if nonzero(c) || nonzero(k) {
        return Ok(None);
    }
    if !word.keeps_record() {
        return Ok(None);
    }
    let records = word.recorded()?;
    let step = word.operands().step();
    let quarter_g = step * contact.conductance() / integer(4);
    let unit = word
        .operands()
        .lattice()
        .map_or_else(Rat::zero, |l| l.transient().unit());
    let select = contact.selection();
    let mut energy = [Rat::zero(), Rat::zero()];
    let mut work = [Rat::zero(), Rat::zero()];
    let (mut heat, mut solve_defect, mut split_defect) = (Rat::zero(), Rat::zero(), Rat::zero());
    let mut ticks = 0usize;
    for pair in records.windows(2) {
        let (before, after) = (&pair[0], &pair[1]);
        let Some(omega) = before.rates.get(declaration.contact) else {
            continue;
        };
        let project = |ring: usize, end: usize, positions: &[usize]| {
            positions
                .iter()
                .map(|&i| {
                    integer(2) * &before.anchors[ring][i]
                        - &before.arrivals[declaration.contact][end][i]
                })
                .collect::<Vec<Rat>>()
        };
        let alpha = [project(from, 0, select.0), project(to, 1, select.1)];
        let raw_beta = [
            alpha[0]
                .iter()
                .zip(omega)
                .map(|(a, w)| a - integer(2) * w / contact.conductance())
                .collect::<Vec<_>>(),
            alpha[1]
                .iter()
                .zip(omega)
                .map(|(a, w)| a + integer(2) * w / contact.conductance())
                .collect::<Vec<_>>(),
        ];
        let beta = [
            select
                .0
                .iter()
                .map(|&i| after.arrivals[declaration.contact][0][i].clone())
                .collect::<Vec<_>>(),
            select
                .1
                .iter()
                .map(|&i| after.arrivals[declaration.contact][1][i].clone())
                .collect::<Vec<_>>(),
        ];
        let norm = |v: &[Rat]| v.iter().map(|x| x * x).sum::<Rat>();
        for end in 0..energy.len() {
            let outgoing = &quarter_g * norm(&alpha[end]);
            work[end] += &outgoing - &quarter_g * norm(&beta[end]);
            energy[end] += outgoing;
            split_defect += &quarter_g * (norm(&beta[end]) - norm(&raw_beta[end]));
        }
        heat += step * dot(omega, &d.apply(omega)?);
        let solved: Vec<_> = omega
            .iter()
            .map(|w| integer(2) * step * w / contact.conductance())
            .collect();
        let right: Vec<_> = alpha[0]
            .iter()
            .zip(&alpha[1])
            .map(|(a, b)| step * (a - b))
            .collect();
        solve_defect +=
            crate::hnn::propagation::transit_defect(contact, &solved, omega, &right, &unit).0;
        ticks += 1;
    }
    if ticks == 0 {
        return Ok(None);
    }
    let source = usize::from(declaration.rings[0] == to);
    let sink = 1 - source;
    let attained = AttainedContact {
        contact: declaration.contact,
        source_ring: declaration.rings[0],
        sink_ring: declaration.rings[1],
        outgoing_energy: [energy[source].clone(), energy[sink].clone()],
        source_work: work[source].clone(),
        sink_work: -&work[sink],
        heat,
        solve_defect,
        split_defect,
    };
    if &attained.source_work - &attained.sink_work
        != &attained.heat - &attained.solve_defect - &attained.split_defect
    {
        return refuse(
            "the attained nonstoring contact interval closes with its actual signed solve and split defects",
        );
    }
    Ok(Some(attained))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geometry::{RatVec3, screw::ScrewGenerator};
    use crate::hnn::constitution::ContinuingState;
    use crate::hnn::field::FieldDeclaration;
    use crate::hnn::port::ExecutionPort;
    use crate::hnn::tests::support::encoded;

    fn mounted() -> (Reference, Resident, ReceivingPhases) {
        mounted_with_storage(false)
    }

    fn mounted_with_storage(storing: bool) -> (Reference, Resident, ReceivingPhases) {
        let mut declaration = FieldDeclaration::campaign_one(1 << 16);
        declaration.alphabet = 2;
        for ring in &mut declaration.rings {
            ring.period = 2;
            ring.initial = 0;
            ring.lock = vec![0];
            ring.reflector = vec![0, 1];
            ring.screw = ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero());
            ring.placements = vec![RatVec3::from_i64(1, 0, 0), RatVec3::from_i64(-1, 0, 0)];
        }
        for contact in &mut declaration.contacts {
            contact.channel = vec![(0, 0)];
            contact.exponent = Rat::zero();
        }
        declaration.receivers[0].depth = 1;
        declaration.receivers[0].receiving_prior = 0;
        let mut receiver = declaration.receivers[0].clone();
        receiver.ring = 3;
        declaration.receivers.push(receiver);
        let field = Field::declare(declaration.by_lattice_rule()).unwrap();
        let mut theta = Constitution::initial(&field, u64::MAX).unwrap();
        let width = field.contact(2).width();
        let storage = if storing {
            ExactRatMatrix::identity(width).unwrap()
        } else {
            ExactRatMatrix::zero(width, width).unwrap()
        };
        theta = theta
            .with_channel(
                2,
                storage,
                ExactRatMatrix::zero(width, width).unwrap(),
                ExactRatMatrix::identity(width).unwrap(),
            )
            .unwrap();
        let reference = Reference::new(8, u64::MAX)
            .with_consolidation_contact(&field, 2, 2, 3)
            .unwrap();
        let mut resident = reference
            .mount_with(&field, &Current::at_rest(&field), theta)
            .unwrap();
        let source = encoded(&field, &[0, 1, 0]);
        let (mut at, mut moment) = (0, None);
        while at < source.len() {
            let (id, receipt) = reference
                .ingest(
                    &mut resident,
                    moment.as_ref(),
                    &source.part(at..source.len()).unwrap(),
                )
                .unwrap();
            at += receipt.forward.cells;
            moment = Some(id);
            if receipt.forward.carry_out {
                let admitted = resident.admitted().to_vec();
                reference.close_aeon(&mut resident, &admitted).unwrap();
            }
        }
        let phases = ReceivingPhases::declare(
            &field,
            resident.constitution(),
            resident.current(),
            &field.receivers()[1],
        )
        .unwrap();
        (reference, resident, phases)
    }

    fn compare(
        reference: &Reference,
        resident: &mut Resident,
        phases: &ReceivingPhases,
    ) -> StagedId {
        let moment = resident.moments().next().unwrap();
        let pending = reference.refine(resident, &moment, phases).unwrap().0;
        let target = encoded(&resident.field, &[1, 0]);
        reference.compare(resident, pending, &target).unwrap().0
    }

    fn law() -> LocalResponseLaw {
        LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap()
    }

    #[test]
    fn actual_contact_interval_is_attained_and_closes_before_the_word_is_consumed() {
        let (reference, mut resident, phases) = mounted();
        let staged = compare(&reference, &mut resident, &phases);
        let witness = resident.staged[&staged].consolidation.as_ref().unwrap();
        let c = witness
            .input
            .contact
            .as_ref()
            .expect("actual nonstoring contact interval");
        assert_eq!(
            &c.source_work - &c.sink_work,
            &c.heat - &c.solve_defect - &c.split_defect
        );
        assert!(c.outgoing_energy.iter().any(|x| x.is_positive()));
        assert!(witness.bits > 0);
        assert!(witness.input.effort.iter().all(Option::is_none));
    }

    #[test]
    fn held_missing_effort_keeps_the_same_complete_ordinary_learning() {
        let (reference, mut joined, phases) = mounted();
        let mut ordinary = joined.fork_unstaged().unwrap();
        let js = compare(&reference, &mut joined, &phases);
        let os = compare(&reference, &mut ordinary, &phases);
        let original = joined.constitution.clone();
        let jr = reference
            .respond_locally_consolidating(
                &mut joined,
                js,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let or = reference
            .respond_locally(
                &mut ordinary,
                os,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        assert!(matches!(
            jr.response.consolidation,
            Some(crate::hnn::constitution::response::LocalConsolidationReading::Held { .. })
        ));
        assert_eq!(joined.constitution, ordinary.constitution);
        assert_ne!(original, joined.constitution);
        assert_eq!(jr.response.landmarks, or.response.landmarks);
        assert!(jr.response.landmarks > 0 && jr.response.receiving > 0);
        assert_eq!(joined.current, ordinary.current);
        assert_eq!(
            joined.moments.values().collect::<Vec<_>>(),
            ordinary.moments.values().collect::<Vec<_>>()
        );
        assert_eq!(joined.carried, ordinary.carried);
        assert!(matches!(
            reference.respond_locally_consolidating(
                &mut joined,
                js,
                &law(),
                LocalResponseAuditRequest::NotRequested
            ),
            Err(HnnError::UnknownHandle { .. })
        ));
    }

    #[test]
    fn late_motion_cannot_reuse_the_earlier_contact_interval() {
        let (reference, mut resident, phases) = mounted();
        let staged = compare(&reference, &mut resident, &phases);
        let moment = resident.moments().next().unwrap();
        reference.refine(&mut resident, &moment, &phases).unwrap();
        let before = format!("{resident:?}");
        assert!(
            reference
                .respond_locally_consolidating(
                    &mut resident,
                    staged,
                    &law(),
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(before, format!("{resident:?}"));
    }

    #[test]
    fn foreign_fork_and_resource_refusals_do_not_publish_or_lose_the_comparison() {
        let (reference, mut resident, phases) = mounted();
        let mut foreign = resident.fork().unwrap();
        let staged = compare(&reference, &mut resident, &phases);
        let foreign_stage = compare(&reference, &mut foreign, &phases);
        let before = format!("{foreign:?}");
        assert!(
            reference
                .respond_locally_consolidating(
                    &mut foreign,
                    staged,
                    &law(),
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(before, format!("{foreign:?}"));
        assert!(foreign.staged.contains_key(&foreign_stage));
        let mut constrained = reference.clone();
        constrained.budget = 0;
        let before = format!("{resident:?}");
        assert!(
            constrained
                .respond_locally_consolidating(
                    &mut resident,
                    staged,
                    &law(),
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(before, format!("{resident:?}"));
        reference
            .respond_locally(
                &mut resident,
                staged,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        assert!(!resident.staged.contains_key(&staged));
    }

    #[test]
    fn registration_requires_both_actual_receiving_loci() {
        let (_, resident, _) = mounted();
        assert!(
            Reference::new(8, u64::MAX)
                .with_consolidation_contact(&resident.field, 0, 0, 1)
                .is_err()
        );
        assert!(
            Reference::new(8, u64::MAX)
                .with_consolidation_contact(&resident.field, 2, 0, 3)
                .is_err()
        );
    }

    #[test]
    fn unsupported_storing_contact_holds_policy_and_keeps_ordinary_learning() {
        let (reference, mut joined, phases) = mounted_with_storage(true);
        let mut ordinary = joined.fork_unstaged().unwrap();
        let js = compare(&reference, &mut joined, &phases);
        let os = compare(&reference, &mut ordinary, &phases);
        assert!(
            joined.staged[&js]
                .consolidation
                .as_ref()
                .unwrap()
                .input
                .contact
                .is_none()
        );
        let returned = reference
            .respond_locally_consolidating(
                &mut joined,
                js,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        reference
            .respond_locally(
                &mut ordinary,
                os,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        assert!(matches!(
            returned.response.consolidation,
            Some(crate::hnn::constitution::response::LocalConsolidationReading::Held { .. })
        ));
        assert_eq!(joined.constitution, ordinary.constitution);
        assert_eq!(joined.current, ordinary.current);
        assert_eq!(joined.carried, ordinary.carried);
    }

    #[test]
    fn held_publication_cold_continues_and_cannot_reuse_its_interval() {
        let (reference, mut live, phases) = mounted();
        let staged = compare(&reference, &mut live, &phases);
        assert!(live.continuing_state(live.field.sources()[0]).is_err());
        reference
            .respond_locally_consolidating(
                &mut live,
                staged,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let field = live.field.clone();
        let saved = live.continuing_state(field.sources()[0]).unwrap();
        assert!(saved.passage().unwrap().starts_with("resident-passage 7\n"));
        let saved = ContinuingState::from_text(&saved.to_text()).unwrap();
        let mut cold = reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                Constitution::initial(&field, u64::MAX).unwrap(),
                &saved,
            )
            .unwrap();
        assert_eq!(cold.constitution, live.constitution);
        assert_eq!(cold.current, live.current);
        assert_eq!(cold.carried, live.carried);
        assert_eq!(cold.ledger, live.ledger);
        assert_eq!(cold.continuing_state(field.sources()[0]).unwrap(), saved);
        let before = format!("{cold:?}");
        assert!(
            reference
                .respond_locally_consolidating(
                    &mut cold,
                    staged,
                    &law(),
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(before, format!("{cold:?}"));
        let phases = ReceivingPhases::declare(
            &field,
            live.constitution(),
            live.current(),
            &field.receivers()[1],
        )
        .unwrap();
        let lm = live.moments().next().unwrap();
        let cm = cold.moments().next().unwrap();
        let lp = reference.refine(&mut live, &lm, &phases).unwrap().0;
        let cp = reference.refine(&mut cold, &cm, &phases).unwrap().0;
        assert_eq!(
            reference.release_faces(&live, &lp).unwrap(),
            reference.release_faces(&cold, &cp).unwrap()
        );
        // The genuine next target is introduced only after both later reads.
        let target = encoded(&field, &[0, 1]);
        let (_, lr) = reference.compare(&mut live, lp, &target).unwrap();
        let (_, cr) = reference.compare(&mut cold, cp, &target).unwrap();
        assert_eq!(lr.forward, cr.forward);
    }
}
