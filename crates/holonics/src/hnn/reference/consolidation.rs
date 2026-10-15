//! An actual contact interval and its single ordinary publication owner.
//! The original Word is borrowed before its adjoint consumes it. Its existing
//! primal coordinates are reduced to bounded work readings, never replayed.

use super::*;
use crate::hnn::constitution::consolidation::AttainedContact;
use crate::hnn::constitution::response::{LocalConsolidationInput, LocalResponseLaw};
use crate::hnn::constitution::{LinearLocus, NormalLaw};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsolidationContact {
    pub(super) contact: usize,
    rings: [usize; 2],
    loci: [LinearLocus; 2],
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
        self,
        field: &Field,
        contact: usize,
        source: usize,
        sink: usize,
    ) -> Result<Self, HnnError> {
        self.with_confidence_transport(
            field,
            contact,
            LinearLocus::Receiving(source),
            LinearLocus::Receiving(sink),
        )
    }

    /// Register a genuine normal-law donor and a receiving locus at the two
    /// actual ends of this Field contact. The declaration supplies no confidence
    /// or observation. Their contemporary priors and clocks are read at issuance.
    pub fn with_confidence_transport(
        mut self,
        field: &Field,
        contact: usize,
        donor: LinearLocus,
        recipient: LinearLocus,
    ) -> Result<Self, HnnError> {
        let ring = |locus| match locus {
            LinearLocus::SourcePort(g) | LinearLocus::Contrast(g) | LinearLocus::Receiving(g) => g,
        };
        let (source, sink) = (ring(donor), ring(recipient));
        if !matches!(recipient, LinearLocus::Receiving(_)) {
            return refuse("confidence transport's recipient is an actual receiving normal law");
        }
        let Some(geometry) = field.contacts().get(contact) else {
            return refuse("a consolidation contact is registered in the actual Field");
        };
        let ends = geometry.ends();
        if source == sink || !((source, sink) == ends || (sink, source) == ends) {
            return refuse("consolidation names the two distinct ends of its actual contact");
        }
        let prior = |locus| match locus {
            LinearLocus::Receiving(ring) => field
                .receivers()
                .iter()
                .find(|r| r.ring == ring)
                .map(|r| r.receiving_prior)
                .ok_or(HnnError::MissingReceivingMap { ring }),
            // Source and contrast laws are founded with the existing unit prior.
            // These are declaration fallback values only; capture reads actual P.
            LinearLocus::SourcePort(ring) if field.is_source(ring) => Ok(0),
            LinearLocus::Contrast(_) => Ok(0),
            LinearLocus::SourcePort(ring) => Err(HnnError::MissingSourcePort { ring }),
        };
        self.consolidation = Some(ConsolidationContact {
            contact,
            rings: [source, sink],
            loci: [donor, recipient],
            declared_priors: [prior(donor)?, prior(recipient)?],
        });
        Ok(self)
    }

    /// Consume the original comparison once. Unsupported donation material or
    /// inadmissible transfer holds only that policy and leaves ordinary learning active.
    /// Alignment is diagnostic; no current donor comparison effort is required.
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
        self.respond_locally_consolidating_realized(
            resident,
            staged,
            law,
            audit,
            &mut crate::hnn::constitution::response::realization::HostLocalResponseArithmetic,
        )
    }

    /// The original confidence policy and publication with explicitly placed
    /// prepared Gram arithmetic. Policy admission and all carries remain native.
    pub fn respond_locally_consolidating_realized(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        arithmetic: &mut dyn crate::hnn::constitution::response::realization::LocalResponseArithmetic,
    ) -> Result<
        LocalResponseReturn<crate::hnn::constitution::response::ConstitutiveResponseReading>,
        HnnError,
    > {
        Ok(self
            .prepare_local_response_consolidating_realized(resident, staged, law, arithmetic)?
            .commit(audit))
    }

    pub(super) fn prepare_local_response_consolidating_realized<'r>(
        &self,
        resident: &'r mut Resident,
        staged: StagedId,
        law: &LocalResponseLaw,
        arithmetic: &mut dyn crate::hnn::constitution::response::realization::LocalResponseArithmetic,
    ) -> Result<
        super::local_response::PreparedLocalResponsePublication<
            'r,
            crate::hnn::constitution::response::ConstitutiveResponseReading,
        >,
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
                let (next, reading) = theta.respond_locally_realized(
                    deposit,
                    retained,
                    held,
                    law,
                    Some(&input),
                    arithmetic,
                )?;
                super::local_response::receiving_mesh_admission::admit(
                    held.field(),
                    theta,
                    &next,
                    deposit,
                    retained,
                    &reading,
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
        prepared.admit_standing(self)
    }
}

impl ConsolidationContact {
    pub(super) fn capture_signature(&self) -> Vec<u64> {
        let locus = |l| match l { LinearLocus::SourcePort(g)=>(0,g),LinearLocus::Contrast(g)=>(1,g),LinearLocus::Receiving(g)=>(2,g) };
        let (a,g)=locus(self.loci[0]); let (b,h)=locus(self.loci[1]);
        vec![self.contact as u64,self.rings[0] as u64,self.rings[1] as u64,a,g as u64,b,h as u64,self.declared_priors[0] as u64,self.declared_priors[1] as u64]
    }
}

impl ConsolidationWitness {
    pub(super) fn capture_signature(&self) -> Vec<u64> { self.declaration.capture_signature() }
    pub(super) fn capture(
        resident: &Resident,
        declaration: ConsolidationContact,
        contact: Option<AttainedContact>,
    ) -> Result<Self, HnnError> {
        let priors: Vec<_> = declaration
            .loci
            .iter()
            .enumerate()
            .map(|(end, &locus)| {
                normal_law(&resident.constitution, locus)
                    .map(NormalLaw::prior_scale)
                    // The registered Field's actual fixed prior remains defined even
                    // if this receiving law is released/unavailable. The numerical
                    // owner holds that scope before using any missing law.
                    .unwrap_or(declaration.declared_priors[end])
            })
            .collect();
        let input = LocalConsolidationInput {
            rings: declaration.rings,
            loci: declaration.loci,
            prior_scales: [priors[0], priors[1]],
            // Alignment is an optional diagnostic. Actual retained confidence,
            // contact work and the recipient's current observation own admission.
            effort: [None, None],
            contact,
        };
        let ratio_bits = input.contact.as_ref().map_or(0, |c| {
            c.interval.ratio_bits()
                + c.outgoing_energy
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
            + u64::from(usize::BITS + 2) * declaration.loci.len() as u64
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
                .loci
                .map(|l| resident.constitution.clock(l.locus())),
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
                    .loci
                    .map(|l| resident.constitution.clock(l.locus()))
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

fn normal_law(theta: &Constitution, locus: LinearLocus) -> Option<&NormalLaw> {
    match locus {
        LinearLocus::SourcePort(g) => theta.source_law(g),
        LinearLocus::Contrast(g) => Some(theta.contrast_law(g)),
        LinearLocus::Receiving(g) => theta.receiving_law(g),
    }
}

// The test changes only the computational partition of the SAME unrun Word.
// It retains the ordinary source/opening, ring population, absolute clock,
// logical stations and single terminal junction. No new observation is made.
#[cfg(test)]
thread_local! {
    static READ_PARTITION: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(super) fn partitioned_read_for_test<'c>(
    ratio: &PendingRatio,
    field: &'c Field,
    theta: &Constitution,
    charts: &mut Charts,
    opening: &WordOpening,
    rides: bool,
) -> Result<Option<(Word<'c>, Faces)>, HnnError> {
    let Some(split) = READ_PARTITION.with(|p| p.get()) else {
        return Ok(None);
    };
    let mut word = ratio.open_on(field, theta, charts, opening)?;
    let phases = ratio.phases();
    let current = ratio.current(field)?;
    if rides && crate::hnn::word::variation::ring::RingRun::admits(&word) {
        let run = crate::hnn::word::variation::ring::RingRun::open(
            &word,
            theta,
            phases,
            &current,
            &opening.support(field),
        )?;
        word.with_ring_run(run)?;
    }
    let ticks = phases.junction_steps() - 1;
    if split == 0 || split >= ticks {
        return refuse("the subdivision is internal to the existing full ticks");
    }
    word.run(split)?;
    word.run(ticks - split)?;
    word.last_junction()?;
    let reads = phases
        .epochs()
        .map(|epoch| {
            phases.read(
                field,
                theta,
                &current,
                word.anchor(epoch, phases.ring())
                    .expect("attained logical station"),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some((word, Faces::of_reads(&reads, phases.grain())?)))
}

/// Read one actual kept primal interval without rerunning its solves or transits.
/// Each pair of records is ONE full native tick; the terminal junction contributes none.
pub(super) fn read_contact_interval(
    word: &crate::hnn::word::Word<'_>,
    declaration: ConsolidationContact,
) -> Result<Option<AttainedContact>, HnnError> {
    use crate::hnn::constitution::consolidation::{ContactInterval, ContactWorkTick};
    let Some(contact) = word.operands().contacts().get(declaration.contact) else {
        return refuse("a contact interval uses the producing Word's registered operands");
    };
    let (from, to) = contact.ends();
    if !((from, to) == (declaration.rings[0], declaration.rings[1])
        || (to, from) == (declaration.rings[0], declaration.rings[1]))
    {
        return refuse("a contact interval keeps the registered orientation");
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
    let solve_scale = contact.wave_scales(step)[0].clone();
    let select = contact.selection();
    let (c, k, d) = contact.forms();
    let source = usize::from(declaration.rings[0] == to);
    let sink = 1 - source;
    let energy = |u: &[Rat], w: &[Rat]| -> Result<[Rat; 2], HnnError> {
        Ok([
            dot(w, &c.apply(w)?) / integer(2),
            dot(u, &k.apply(u)?) / integer(2),
        ])
    };
    let norm = |v: &[Rat]| v.iter().map(|x| x * x).sum::<Rat>();
    let mut interval = ContactInterval::default();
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
        let state = &before.states[declaration.contact];
        let next = &after.states[declaration.contact];
        let raw_u = state[0]
            .iter()
            .zip(omega)
            .map(|(u, w)| u + step * w)
            .collect::<Vec<_>>();
        let raw_w = state[1]
            .iter()
            .zip(omega)
            .map(|(w, o)| integer(2) * o - w)
            .collect::<Vec<_>>();
        let old_energy = energy(&state[0], &state[1])?;
        let new_energy = energy(&next[0], &next[1])?;
        let raw_energy = energy(&raw_u, &raw_w)?;
        let mut split = new_energy
            .iter()
            .zip(&raw_energy)
            .map(|(a, b)| a - b)
            .sum::<Rat>();
        let outgoing = [&quarter_g * norm(&alpha[0]), &quarter_g * norm(&alpha[1])];
        let work = [
            &outgoing[0] - &quarter_g * norm(&beta[0]),
            &outgoing[1] - &quarter_g * norm(&beta[1]),
        ];
        for end in 0..2 {
            split += &quarter_g * (norm(&beta[end]) - norm(&raw_beta[end]));
        }
        let stored = c.apply(&state[1])?;
        let stiffened = k.apply(&state[0])?;
        let right = (0..omega.len())
            .map(|i| {
                step * (&alpha[0][i] - &alpha[1][i]) + integer(2) * &stored[i]
                    - step * &stiffened[i]
            })
            .collect::<Vec<_>>();
        let solved = omega
            .iter()
            .map(|w| integer(2) * step * w / contact.conductance())
            .collect::<Vec<_>>();
        let solve = crate::hnn::propagation::transit_defect(
            contact,
            &solved,
            omega,
            &right,
            &(&unit * &solve_scale),
        )
        .0;
        interval.record(ContactWorkTick {
            outgoing_energy: [outgoing[source].clone(), outgoing[sink].clone()],
            port_work: [work[source].clone(), -&work[sink]],
            storage_change: [
                &new_energy[0] - &old_energy[0],
                &new_energy[1] - &old_energy[1],
            ],
            heat: step * dot(omega, &d.apply(omega)?),
            solve_defect: solve,
            split_defect: split,
        })?;
    }
    if interval.charging_ticks == 0 && interval.releasing_ticks == 0 {
        return Ok(None);
    }
    if !interval.closes() {
        return refuse(
            "the attained stored-contact interval closes at its original native tick partition",
        );
    }
    Ok(Some(AttainedContact {
        contact: declaration.contact,
        source_ring: declaration.rings[0],
        sink_ring: declaration.rings[1],
        outgoing_energy: interval.outgoing_energy.clone(),
        source_work: interval.source_work(),
        sink_work: interval.sink_work(),
        heat: interval.heat.clone(),
        solve_defect: interval.solve_defect.clone(),
        split_defect: interval.split_defect.clone(),
        interval,
    }))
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
        let (reference, field, theta) = declared_contact(storing);
        let mut resident = reference
            .mount_with(&field, &Current::at_rest(&field), theta)
            .unwrap();
        let source = encoded(&field, &[0, 1, 0]);
        enter_all(&reference, &mut resident, None, &source);
        let phases = ReceivingPhases::declare(
            &field,
            resident.constitution(),
            resident.current(),
            &field.receivers()[1],
        )
        .unwrap();
        (reference, resident, phases)
    }

    fn declared_contact(storing: bool) -> (Reference, Field, Constitution) {
        declared_contact_at(storing, 2, [2, 3])
    }

    fn declared_contact_at(
        storing: bool,
        contact: usize,
        roles: [usize; 2],
    ) -> (Reference, Field, Constitution) {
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
        declaration.receivers[0].ring = roles[0];
        let mut receiver = declaration.receivers[0].clone();
        receiver.ring = roles[1];
        declaration.receivers.push(receiver);
        let field = Field::declare(declaration.by_lattice_rule()).unwrap();
        let mut theta = Constitution::initial(&field, u64::MAX).unwrap();
        let width = field.contact(contact).width();
        let storage = if storing {
            ExactRatMatrix::identity(width).unwrap()
        } else {
            ExactRatMatrix::zero(width, width).unwrap()
        };
        theta = theta
            .with_channel(
                contact,
                storage,
                ExactRatMatrix::zero(width, width).unwrap(),
                ExactRatMatrix::identity(width).unwrap(),
            )
            .unwrap();
        let reference = Reference::new(8, u64::MAX)
            .with_consolidation_contact(&field, contact, roles[0], roles[1])
            .unwrap();
        (reference, field, theta)
    }

    fn enter_all(
        reference: &Reference,
        resident: &mut Resident,
        mut moment: Option<MomentId>,
        source: &Encoded,
    ) -> MomentId {
        let mut at = 0;
        while at < source.len() {
            let (id, receipt) = reference
                .ingest(
                    resident,
                    moment.as_ref(),
                    &source.part(at..source.len()).unwrap(),
                )
                .unwrap();
            at += receipt.forward.cells;
            moment = Some(id);
            if receipt.forward.carry_out {
                let admitted = resident.admitted().to_vec();
                reference.close_aeon_observed(resident, &admitted).unwrap();
            }
        }
        moment.unwrap()
    }

    fn confidence(resident: &Resident, ring: usize) -> Rat {
        confidence_at(resident, Locus::ReceivingMap(ring))
    }

    fn confidence_at(resident: &Resident, locus: Locus) -> Rat {
        let law = match locus {
            Locus::ReceivingMap(ring) => resident.constitution.receiving_law(ring).unwrap(),
            Locus::SourcePort(ring) => resident.constitution.source_law(ring).unwrap(),
            Locus::Element(ring) => resident.constitution.contrast_law(ring),
            _ => panic!("confidence belongs to a declared normal law"),
        };
        let p = Rat::from_integer(BigInt::one() << law.prior_scale());
        let g = law.gram();
        let r = law.gram_remainder();
        (0..g.rows())
            .map(|i| (g.get(i, i).unwrap() + r.get(i, i).unwrap()) / &p - Rat::one())
            .sum()
    }

    fn compare_actual_section(
        reference: &Reference,
        resident: &mut Resident,
        receiver: usize,
        actual: &Encoded,
    ) -> StagedId {
        actual_section_read(reference, resident, receiver, actual).0
    }

    fn actual_section_read(
        reference: &Reference,
        resident: &mut Resident,
        receiver: usize,
        actual: &Encoded,
    ) -> (StagedId, Faces) {
        let phases = ReceivingPhases::declare(
            &resident.field,
            resident.constitution(),
            resident.current(),
            &resident.field.receivers()[receiver],
        )
        .unwrap();
        let moment = resident.moments().next().unwrap();
        let pending = reference.refine(resident, &moment, &phases).unwrap().0;
        let deciding_faces = reference.release_faces(resident, &pending).unwrap();
        loop {
            let receipt = reference.return_section(resident, pending, actual).unwrap();
            assert!(receipt.refusal.is_none());
            if receipt
                .arrival
                .as_ref()
                .is_some_and(|r| r.forward.carry_out)
            {
                let admitted = resident.admitted().to_vec();
                reference.close_aeon_observed(resident, &admitted).unwrap();
            }
            if receipt.complete() {
                break;
            }
        }
        (
            reference.compare(resident, pending, actual).unwrap().0,
            deciding_faces,
        )
    }

    fn warmed_source() -> (Reference, Resident, crate::hnn::encoding::DrivenEntrance) {
        warmed_source_with_storage(false)
    }

    fn warmed_source_with_storage(
        storing: bool,
    ) -> (Reference, Resident, crate::hnn::encoding::DrivenEntrance) {
        use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
        // SourcePort is an explicitly allowed donor law, distinct from the
        // receiving maps whose earlier actual controls retained no confidence.
        // Its confidence must come from actual earlier issued comparisons.
        let (reference, field, theta) = declared_contact_at(false, 1, [1, 2]);
        // The stored arm retains the actual initial C/K/D on contact 0.
        // The earlier nonstoring control remains a separately declared material.
        let width = field.contact(0).width();
        let theta = if storing {
            theta
        } else {
            theta
                .with_channel(
                    0,
                    ExactRatMatrix::zero(width, width).unwrap(),
                    ExactRatMatrix::zero(width, width).unwrap(),
                    ExactRatMatrix::identity(width).unwrap(),
                )
                .unwrap()
        };
        let reference = reference
            .with_confidence_transport(
                &field,
                0,
                LinearLocus::SourcePort(0),
                LinearLocus::Receiving(1),
            )
            .unwrap();
        let mut resident = reference
            .mount_with(&field, &Current::at_rest(&field), theta)
            .unwrap();
        let donor = Locus::SourcePort(0);
        assert_eq!(confidence_at(&resident, donor), Rat::zero());
        let entrance =
            DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap())
                .unwrap();
        let source = entrance.admit(&field, &[vec![0, 1, 0]]).unwrap().remove(0);
        enter_all(&reference, &mut resident, None, &source);
        // Two distinct exterior arrivals, each compared/published once. Neither
        // arrival's target enters its own earlier deciding read.
        for labels in [vec![1, 0], vec![0, 1]] {
            let actual = entrance.admit(&field, &[labels]).unwrap().remove(0);
            let staged = compare_actual_section(&reference, &mut resident, 0, &actual);
            let current = resident.current.clone();
            let carried = resident.carried.clone();
            let moments = resident.moments.clone();
            let returned = reference
                .respond_locally(
                    &mut resident,
                    staged,
                    &law(),
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            assert!(returned.response.receiving > 0);
            assert_eq!(resident.current, current);
            assert_eq!(resident.carried, carried);
            assert_eq!(resident.moments, moments);
        }
        assert!(
            confidence_at(&resident, donor).is_positive(),
            "real donor confidence {}",
            confidence_at(&resident, donor)
        );
        (reference, resident, entrance)
    }

    #[test]
    fn source_donor_confidence_is_formed_by_prior_real_section_reception() {
        let (_, resident, _) = warmed_source();
        assert!(confidence_at(&resident, Locus::SourcePort(0)).is_positive());
    }

    #[test]
    fn actual_stored_contact_exchanges_its_charging_work_once_under_native_chunking() {
        use crate::hnn::constitution::response::LocalConsolidationReading;
        let (reference, mut whole, entrance) = warmed_source_with_storage(true);
        // The two actual preceding ordinary returns have already started the
        // receiving codec. The next genuine donation must compose with it,
        // rather than become UnsupportedNormalLaw after the first response.
        let installed = whole.constitution.receiving_precision_mesh(1).unwrap();
        let installed_law = whole.constitution.receiving_law(1).unwrap();
        assert!(
            installed_law
                .map_remainder()
                .entries()
                .iter()
                .any(|r| !r.is_zero())
        );
        let field = whole.field.clone();
        assert!(
            whole
                .constitution
                .contact_storage(0)
                .entries()
                .iter()
                .any(|x| !x.is_zero())
        );
        assert!(
            whole
                .constitution
                .contact_stiffness(0)
                .entries()
                .iter()
                .any(|x| !x.is_zero())
        );
        let mut pieces = whole.fork_unstaged().unwrap();
        let actual = entrance.admit(&field, &[vec![1, 1]]).unwrap().remove(0);
        let (ws, wf) = actual_section_read(&reference, &mut whole, 0, &actual);
        struct Reset(Option<usize>);
        impl Drop for Reset {
            fn drop(&mut self) {
                READ_PARTITION.with(|p| p.set(self.0));
            }
        }
        let guard = Reset(READ_PARTITION.with(|p| p.replace(Some(1))));
        let (ps, pf) = actual_section_read(&reference, &mut pieces, 0, &actual);
        drop(guard);
        assert_eq!(wf, pf);
        let work = whole.staged[&ws]
            .consolidation
            .as_ref()
            .unwrap()
            .input
            .contact
            .clone()
            .unwrap();
        assert_eq!(
            Some(&work),
            pieces.staged[&ps]
                .consolidation
                .as_ref()
                .unwrap()
                .input
                .contact
                .as_ref()
        );
        assert!(work.interval.closes());
        assert!(work.interval.charging_work[0].is_positive(), "{work:?}");
        assert!(work.interval.storage_charge.iter().any(|x| x.is_positive()));
        let before = whole.constitution.clone();
        let current = whole.current.clone();
        let carried = whole.carried.clone();
        let source = whole.moments.clone();
        let wr = reference
            .respond_locally_consolidating(
                &mut whole,
                ws,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let pr = reference
            .respond_locally_consolidating(
                &mut pieces,
                ps,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        assert_eq!(whole.constitution, pieces.constitution);
        assert_eq!(wr.response, pr.response);
        let Some(LocalConsolidationReading::Prepared(policy)) = &wr.response.consolidation else {
            panic!(
                "actual storing contact did not exchange: {:?}",
                wr.response.consolidation
            );
        };
        assert_eq!(
            policy.fraction,
            &work.interval.charging_work[0] / &work.outgoing_energy[0]
        );
        assert!(policy.transferred.is_positive());
        assert!(wr.response.map_precision_started.is_empty());
        let continued = whole.constitution.receiving_precision_mesh(1).unwrap();
        assert_eq!(continued.1, installed.1);
        assert!(continued.0.exponent() >= installed.0.exponent());
        assert!(
            whole
                .constitution
                .receiving_law(1)
                .unwrap()
                .chart()
                .certificate()
                <= &whole
                    .constitution
                    .chart_rule(Locus::ReceivingMap(1))
                    .unwrap()
                    .target()
        );
        assert!(wr.response.families.iter().any(|family|
            family.locus == Locus::ReceivingMap(1)
                && family.metric_timing == crate::hnn::constitution::response::LocalMetricTiming::AfterConfidenceTransport));
        assert_eq!(
            &policy.confidence_before[0] + &policy.confidence_before[1],
            &policy.confidence_after[0] + &policy.confidence_after[1]
        );
        assert_eq!(whole.constitution.commit(), before.commit() + 1);
        assert_eq!(whole.current, current);
        assert_eq!(whole.carried, carried);
        assert_eq!(whole.moments, source);
        let once = format!("{whole:?}");
        assert!(
            reference
                .respond_locally_consolidating(
                    &mut whole,
                    ws,
                    &law(),
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(format!("{whole:?}"), once);

        // Reopen the complete contemporary law, including its SAME installed
        // descriptor, signed Map/Gram carries and chart. A new genuine section
        // then exercises this policy and ordinary adaptive response again.
        let state = whole.continuing_state(field.sources()[0]).unwrap();
        let saved = ContinuingState::from_text(&state.to_text()).unwrap();
        let mut cold = reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                Constitution::initial(&field, u64::MAX).unwrap(),
                &saved,
            )
            .unwrap();
        assert_eq!(whole.constitution, cold.constitution);
        assert_eq!(whole.current, cold.current);
        assert_eq!(whole.carried, cold.carried);
        let later = entrance.admit(&field, &[vec![0, 0]]).unwrap().remove(0);
        let (ws, wf) = actual_section_read(&reference, &mut whole, 0, &later);
        let (cs, cf) = actual_section_read(&reference, &mut cold, 0, &later);
        assert_eq!(wf, cf);
        let wr = reference
            .respond_locally_consolidating(
                &mut whole,
                ws,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let cr = reference
            .respond_locally_consolidating(
                &mut cold,
                cs,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        assert_eq!(wr.response, cr.response);
        assert!(wr.response.map_precision_started.is_empty());
        assert!(!matches!(
            wr.response.consolidation,
            Some(LocalConsolidationReading::Held {
                reason:
                    crate::hnn::constitution::consolidation::ConsolidationHold::UnsupportedNormalLaw,
                ..
            })
        ));
        assert_eq!(whole.constitution, cold.constitution);
        assert_eq!(whole.current, cold.current);
        assert_eq!(whole.carried, cold.carried);
    }

    #[test]
    fn internal_word_subdivision_keeps_one_observation_and_one_transport() {
        use crate::hnn::constitution::response::LocalConsolidationReading;
        let (reference, mut whole, entrance) = warmed_source();
        let field = whole.field.clone();
        let mut pieces = whole.fork_unstaged().unwrap();
        let actual = entrance.admit(&field, &[vec![1, 1]]).unwrap().remove(0);
        let (ws, wf) = actual_section_read(&reference, &mut whole, 0, &actual);
        struct Reset(Option<usize>);
        impl Drop for Reset {
            fn drop(&mut self) {
                READ_PARTITION.with(|p| p.set(self.0));
            }
        }
        let guard = Reset(READ_PARTITION.with(|p| p.replace(Some(1))));
        let (ps, pf) = actual_section_read(&reference, &mut pieces, 0, &actual);
        drop(guard);
        assert_eq!(wf, pf);
        let wi = whole.staged[&ws]
            .consolidation
            .as_ref()
            .unwrap()
            .input
            .contact
            .clone();
        let pi = pieces.staged[&ps]
            .consolidation
            .as_ref()
            .unwrap()
            .input
            .contact
            .clone();
        assert_eq!(
            wi, pi,
            "aggregate over all original ticks, not a donation per piece"
        );
        let before = whole.constitution.clone();
        let w = reference
            .respond_locally_consolidating(
                &mut whole,
                ws,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let p = reference
            .respond_locally_consolidating(
                &mut pieces,
                ps,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        assert_eq!(w.response, p.response);
        assert_eq!(whole.constitution, pieces.constitution);
        assert_eq!(whole.current, pieces.current);
        assert_eq!(whole.carried, pieces.carried);
        assert_eq!(whole.constitution.commit(), before.commit() + 1);
        let Some(LocalConsolidationReading::Prepared(reading)) = &w.response.consolidation else {
            panic!(
                "actual supported event must transport: {:?}",
                w.response.consolidation
            );
        };
        for locus in reading.loci {
            assert_eq!(
                whole.constitution.clock(locus.locus()),
                before.clock(locus.locus()) + 1
            );
        }
        // Negative discriminator: replaying one event's aggregate fraction at
        // each computational cut would donate twice and produce a different law.
        assert_ne!(
            reading.confidence_after[0],
            &reading.confidence_after[0] / (Rat::one() + &reading.fraction)
        );
        let unchanged = format!("{pieces:?}");
        assert!(
            reference
                .respond_locally_consolidating(
                    &mut pieces,
                    ps,
                    &law(),
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(unchanged, format!("{pieces:?}"));
        eprintln!(
            "actual_internal_word_subdivision=PASS same_interval=true same_material_and_statistics=true one_commit=true fraction={} transferred={}",
            reading.fraction, reading.transferred
        );
    }

    #[test]
    fn prior_real_confidence_transports_once_and_changes_a_later_real_update() {
        use crate::hnn::constitution::response::LocalConsolidationReading;
        use crate::hnn::constitution::{Carrier, Family};
        let (reference, mut joined, entrance) = warmed_source();
        let field = joined.field.clone();
        let mut ordinary = joined.fork_unstaged().unwrap();
        let actual = entrance.admit(&field, &[vec![1, 1]]).unwrap().remove(0);
        let (js, jf) = actual_section_read(&reference, &mut joined, 0, &actual);
        let (os, of) = actual_section_read(&reference, &mut ordinary, 0, &actual);
        assert_eq!(jf, of);
        assert_eq!(joined.current, ordinary.current);
        assert_eq!(joined.carried, ordinary.carried);
        let before = joined.constitution.clone();
        let current = joined.current.clone();
        let carried = joined.carried.clone();
        let moments = joined.moments.clone();
        let result = reference
            .respond_locally_consolidating(
                &mut joined,
                js,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let ordinary_result = reference
            .respond_locally(
                &mut ordinary,
                os,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let Some(LocalConsolidationReading::Prepared(policy)) = &result.response.consolidation
        else {
            use crate::ratio::linear::inertia::{SymmetricForm, inertia};
            for linear in [LinearLocus::SourcePort(0), LinearLocus::Receiving(1)] {
                let law = normal_law(&before, linear).unwrap();
                let h = law.gram();
                let rem = law.gram_remainder();
                let p = Rat::from_integer(BigInt::one() << law.prior_scale());
                let lattice = before.lattice(linear.locus()).unwrap();
                let half = lattice.unit() / integer(2);
                let g: Vec<Vec<Rat>> = (0..h.rows())
                    .map(|i| {
                        (0..h.columns())
                            .map(|j| h.get(i, j).unwrap() + rem.get(i, j).unwrap())
                            .collect()
                    })
                    .collect();
                let excess: Vec<Vec<Rat>> = g
                    .iter()
                    .enumerate()
                    .map(|(i, row)| {
                        row.iter()
                            .enumerate()
                            .map(|(j, x)| x - if i == j { p.clone() } else { Rat::zero() })
                            .collect()
                    })
                    .collect();
                let confidence: Rat = (0..h.rows()).map(|i| &excess[i][i] / &p).sum();
                eprintln!(
                    "actual_precision_guard locus={linear:?} prior={p} confidence={} gram_lattice={} remainder_range={} full_inertia={:?} excess_inertia={:?}",
                    confidence,
                    h.entries().iter().all(|x| lattice.contains(x)),
                    rem.entries().iter().all(|x| x >= &(-&half) && x < &half),
                    SymmetricForm::from_rows(g).map(|f| inertia(&f)),
                    SymmetricForm::from_rows(excess).map(|f| inertia(&f))
                );
            }
            // Even this genuine precision refusal must not stop ordinary
            // learning, duplicate authority, cold restoration or the next intake.
            assert_eq!(joined.constitution, ordinary.constitution);
            assert_eq!(joined.current, ordinary.current);
            assert_eq!(joined.carried, ordinary.carried);
            let duplicate = format!("{joined:?}");
            assert!(
                reference
                    .respond_locally_consolidating(
                        &mut joined,
                        js,
                        &law(),
                        LocalResponseAuditRequest::NotRequested
                    )
                    .is_err()
            );
            assert_eq!(duplicate, format!("{joined:?}"));
            let saved = joined.continuing_state(field.sources()[0]).unwrap();
            let saved = ContinuingState::from_text(&saved.to_text()).unwrap();
            let mut cold = reference
                .mount_continued(
                    &field,
                    &Current::at_rest(&field),
                    Constitution::initial(&field, u64::MAX).unwrap(),
                    &saved,
                )
                .unwrap();
            let next = entrance.admit(&field, &[vec![0, 0]]).unwrap().remove(0);
            let (jp, jf) = actual_section_read(&reference, &mut joined, 0, &next);
            let (op, of) = actual_section_read(&reference, &mut ordinary, 0, &next);
            let (cp, cf) = actual_section_read(&reference, &mut cold, 0, &next);
            assert_eq!(jf, of);
            assert_eq!(jf, cf);
            reference
                .respond_locally(
                    &mut joined,
                    jp,
                    &law(),
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            reference
                .respond_locally(
                    &mut ordinary,
                    op,
                    &law(),
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            reference
                .respond_locally(
                    &mut cold,
                    cp,
                    &law(),
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            assert_eq!(joined.constitution, ordinary.constitution);
            assert_eq!(joined.constitution, cold.constitution);
            eprintln!("held_actual_ordinary_one_use_cold_next_intake=PASS");
            panic!(
                "actual one-observer confidence policy: {:?}",
                result.response.consolidation
            );
        };
        assert_eq!(
            policy.loci,
            [LinearLocus::SourcePort(0), LinearLocus::Receiving(1)]
        );
        assert!(policy.transferred.is_positive());
        assert!(policy.observation_mass[1].is_positive());
        assert_eq!(
            &policy.confidence_before[0] + &policy.confidence_before[1],
            &policy.confidence_after[0] + &policy.confidence_after[1]
        );
        assert_eq!(
            policy.transferred,
            &policy.fraction * &policy.confidence_before[0] / (Rat::one() + &policy.fraction)
        );
        assert_eq!(joined.constitution.commit(), before.commit() + 1);
        assert_eq!(joined.current, current);
        assert_eq!(joined.carried, carried);
        assert_eq!(joined.moments, moments);
        assert_eq!(
            result.response.landmarks,
            ordinary_result.response.landmarks
        );
        assert_eq!(
            result.response.receiving,
            ordinary_result.response.receiving
        );
        assert_eq!(
            joined
                .constitution
                .receiving_law(1)
                .unwrap()
                .phase_statistics(),
            ordinary
                .constitution
                .receiving_law(1)
                .unwrap()
                .phase_statistics()
        );
        // Policy conservation is before the ordinary observation. The actual
        // current prior movement and released Gram trace have their own terms.
        for (i, linear) in policy.loci.iter().enumerate() {
            let locus = linear.locus();
            let old = normal_law(&before, *linear).unwrap();
            let new = normal_law(&joined.constitution, *linear).unwrap();
            let p = Rat::from_integer(BigInt::one() << old.prior_scale());
            let pn = Rat::from_integer(BigInt::one() << new.prior_scale());
            let n = old.gram().rows();
            let released: Rat = result
                .response
                .released
                .iter()
                .filter(|(l, c, index, _)| {
                    *l == locus && *c == Carrier::Gram && index / n == index % n
                })
                .map(|(_, _, _, r)| r.clone())
                .sum();
            assert_eq!(
                confidence_at(&joined, locus),
                &p / &pn * (&policy.confidence_after[i] + &policy.observation_mass[i])
                    - &released / &pn
            );
            assert_eq!(joined.constitution.clock(locus), before.clock(locus) + 1);
        }
        let unchanged = format!("{joined:?}");
        assert!(
            reference
                .respond_locally_consolidating(
                    &mut joined,
                    js,
                    &law(),
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(unchanged, format!("{joined:?}"));
        let saved = joined.continuing_state(field.sources()[0]).unwrap();
        let saved = ContinuingState::from_text(&saved.to_text()).unwrap();
        let mut cold = reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                Constitution::initial(&field, u64::MAX).unwrap(),
                &saved,
            )
            .unwrap();
        assert_eq!(joined.constitution, cold.constitution);
        assert_eq!(joined.current, cold.current);
        assert_eq!(joined.carried, cold.carried);
        assert_eq!(cold.continuing_state(field.sources()[0]).unwrap(), saved);
        // A NEW genuine observation follows the one policy event. Its ordinary
        // update discriminates transport from withholding; no second policy runs.
        let later = entrance.admit(&field, &[vec![0, 0]]).unwrap().remove(0);
        let (jp, jfaces) = actual_section_read(&reference, &mut joined, 0, &later);
        let (op, ofaces) = actual_section_read(&reference, &mut ordinary, 0, &later);
        let (cp, cfaces) = actual_section_read(&reference, &mut cold, 0, &later);
        assert_eq!(jfaces, cfaces);
        let jr = reference
            .respond_locally(
                &mut joined,
                jp,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let or = reference
            .respond_locally(
                &mut ordinary,
                op,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        let cr = reference
            .respond_locally(
                &mut cold,
                cp,
                &law(),
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        assert_eq!(jr.response, cr.response);
        assert_eq!(joined.constitution, cold.constitution);
        let family = |r: &crate::hnn::constitution::response::ConstitutiveResponseReading| {
            r.families
                .iter()
                .find(|f| f.locus == Locus::ReceivingMap(1) && f.family == Family::Map)
                .cloned()
        };
        let (a, b) = (
            family(&jr.response).expect("later actual receiving direction"),
            family(&or.response).expect("withheld later actual receiving direction"),
        );
        assert_ne!(
            a.requested_delta, b.requested_delta,
            "earlier confidence transport must affect the later genuine receiving update"
        );
        eprintln!(
            "one_observer_actual_policy fraction={} transferred={} confidence_before={:?} confidence_after={:?} observation_mass={:?} later_faces_changed={} later_requested={:?} withheld_requested={:?} later_actual={:?} withheld_actual={:?}",
            policy.fraction,
            policy.transferred,
            policy.confidence_before,
            policy.confidence_after,
            policy.observation_mass,
            jfaces != ofaces,
            a.requested_delta,
            b.requested_delta,
            a.actual_delta,
            b.actual_delta
        );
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
    fn actual_storing_contact_is_read_even_when_confidence_policy_holds() {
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
                .is_some()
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
        assert!(live.continuing_state(live.field.sources()[0]).is_ok());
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
