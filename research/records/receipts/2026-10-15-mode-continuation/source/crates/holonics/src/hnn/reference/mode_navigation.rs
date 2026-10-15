//! Prospective native faces nominate a declared mode; the original reached
//! comparison and finite native publisher alone authorize its construction.
//!
//! The helical pair interaction touches faces/placement and the continuing
//! tube. A fixed declared family is not unknown-dynamics inference or a proof
//! of deficient predecessor capacity. No source occurrence or teacher is kept.

use super::*;
use crate::hnn::constitution::response::realization::LocalResponseArithmetic;
use crate::hnn::constitution::response::{ConstitutiveResponseReading, LocalResponseLaw};
use crate::hnn::ring::{CayleyModeFamily, CayleyModeMember};
use crate::navigator::address::LockAddress;
use crate::receiver::population::port::PortReading;
use std::fmt;
use std::str::FromStr;

fn refused(reason: &'static str) -> HnnError {
    HnnError::Unadmitted { reason }
}
fn population_error(_: crate::receiver::population::PopulationError) -> HnnError {
    refused("the declared native families admit their actual likelihood enclosures")
}

/// Actually allocated exterior space for the complete attained nomination
/// representation. Its exact UTF8 chart is the source-bound Debug reading of
/// these exact objects; this is a capacity admission, not a runtime RSS bound.
/// Each new reading REPLACES this scratch; no sequence of arrivals is retained.
#[derive(Debug)]
pub struct ModeNavigationReserve {
    packed: Vec<u8>,
    used: usize,
}
impl ModeNavigationReserve {
    pub fn allocate(bytes: usize) -> Result<Self, HnnError> {
        let mut packed = Vec::new();
        packed
            .try_reserve_exact(bytes)
            .map_err(|_| refused("the exterior native-mode reserve is actually allocated"))?;
        packed.resize(bytes, 0);
        Ok(Self { packed, used: 0 })
    }
    pub fn capacity_bytes(&self) -> usize {
        self.packed.len()
    }
    pub fn used_bytes(&self) -> usize {
        self.used
    }
    fn admit(&mut self, value: &impl fmt::Debug) -> Result<(), HnnError> {
        let chart = format!("{value:?}");
        if chart.len() > self.packed.len() {
            return Err(refused(
                "the complete attained mode reading exceeds its exterior representation reserve",
            ));
        }
        self.packed[..chart.len()].copy_from_slice(chart.as_bytes());
        self.packed[chart.len()..self.used.max(chart.len())].fill(0);
        self.used = chart.len();
        Ok(())
    }
}

/// The fixed native family declaration and its future-sufficient likelihoods.
/// This is additional exterior controller state, not a replacement native
/// receiving population and not part of ContinuingConstruction by itself.
#[derive(Clone, Debug)]
pub struct ModeNavigation {
    family: CayleyModeFamily,
    members: Vec<CayleyModeMember>,
    descriptions: Vec<u64>,
    population: PortPopulation,
    commit: u64,
    founded: Option<usize>,
    // Capability, not retained mathematical state. Only declaration or a
    // complete native+navigation image restore binds a live issuer.
    owner: Option<Occurrence>,
}

impl PartialEq for ModeNavigation {
    fn eq(&self, other: &Self) -> bool {
        self.family == other.family
            && self.members == other.members
            && self.descriptions == other.descriptions
            && self.population == other.population
            && self.commit == other.commit
            && self.founded == other.founded
    }
}
impl Eq for ModeNavigation {}

impl ModeNavigation {
    pub fn family(&self) -> &CayleyModeFamily {
        &self.family
    }
    pub fn members(&self) -> &[CayleyModeMember] {
        &self.members
    }
    pub fn population(&self) -> &PortPopulation {
        &self.population
    }
    pub fn commit(&self) -> u64 {
        self.commit
    }

    fn admits_binding(&self, resident: &Resident) -> Result<(), HnnError> {
        if self.owner != Some(resident.issuer.occurrence()) {
            return Err(refused(
                "the mode current belongs to this live Resident occurrence",
            ));
        }
        let ring = resident
            .field
            .rings()
            .get(self.family.ring)
            .ok_or_else(|| refused("the mode family names an actual Field ring"))?;
        if self.commit != resident.constitution.commit()
            || self.family.width != ring.width()
            || &self.family.admittance != ring.admittance()
            || &self.family.hop != resident.field.step()
        {
            return Err(refused(
                "the mode population belongs to this complete material, port and clock",
            ));
        }
        Ok(())
    }

    /// Only the existing certified native release can terminate this
    /// controller. A quiet mode or a small likelihood is not a death rule.
    pub fn retired_by_native(&self, resident: &Resident) -> Result<bool, HnnError> {
        self.admits_binding(resident)?;
        let ring = self.family.ring;
        Ok(self.founded.is_some()
            && resident
                .constitution
                .released()
                .contains(&Locus::Resonator(ring))
            && resident.constitution.ring_resonator(ring).is_none()
            && resident.carried.as_ref().is_none_or(|carry| {
                carry.change.resonators[ring].is_none()
                    && carry.change.resonator_phases[ring].is_none()
                    && carry.resonator_momenta[ring].is_none()
            }))
    }

    fn admits(&self, resident: &Resident) -> Result<(), HnnError> {
        self.admits_binding(resident)?;
        if resident
            .constitution
            .released()
            .contains(&Locus::Resonator(self.family.ring))
        {
            return Err(refused(
                "a released mode controller is terminal, never an absent-slot restart",
            ));
        }
        match (
            self.founded,
            resident.constitution.ring_resonator(self.family.ring),
        ) {
            (None, None) => {}
            (Some(j), Some(material))
                if self.members.get(j).is_some_and(|m| {
                    m.material().gain_bases() == material.gain_bases()
                        && material.base_pump().is_none()
                        && material.base_saturation().is_none()
                }) => {}
            _ => {
                return Err(refused(
                    "the nomination's founded member matches its actual immutable native declaration",
                ));
            }
        }
        Ok(())
    }
}

/// Transient prospective reads, issued before any target of this pending
/// comparison has returned. Not Clone: these are discarded after one compare.
#[derive(Debug)]
pub struct PreparedModeRead {
    pending: PendingId,
    occurrence: Occurrence,
    ratio: PendingRatio,
    opening: WordOpening,
    before: ModeNavigation,
    raw: Vec<Faces>,
}
impl PreparedModeRead {
    pub fn raw_faces(&self) -> &[Faces] {
        &self.raw
    }
}

/// Actual likelihood series, before/after posterior enclosures and a strictly
/// separated nominee. A plural posterior never silently chooses a member.
#[derive(Debug)]
pub struct ModeNomination {
    staged: StagedId,
    occurrence: Occurrence,
    before: ModeNavigation,
    after: ModeNavigation,
    likelihoods: Vec<Vec<ExactInterval>>,
    weights: Vec<ExactInterval>,
    selected: Option<usize>,
}
impl ModeNomination {
    pub fn likelihoods(&self) -> &[Vec<ExactInterval>] {
        &self.likelihoods
    }
    pub fn weights(&self) -> &[ExactInterval] {
        &self.weights
    }
    pub fn selected(&self) -> Option<usize> {
        self.selected
    }
}

impl Reference {
    /// Bind an independently DECLARED material family to its actual native
    /// port. C/D provenance is the supplied declaration, never an absent slot.
    /// Priors are the existing Kraft description law, declared before reveal.
    pub fn declare_mode_navigation(
        &self,
        resident: &Resident,
        family: CayleyModeFamily,
        addresses: &[LockAddress],
        descriptions: &[u64],
        reserve: &mut ModeNavigationReserve,
    ) -> Result<ModeNavigation, HnnError> {
        if addresses.len() != descriptions.len() {
            return Err(refused(
                "each declared native member has its own prefix description",
            ));
        }
        if addresses
            .iter()
            .enumerate()
            .any(|(j, a)| addresses[..j].contains(a))
        {
            return Err(refused(
                "the declared native family has no duplicate addresses",
            ));
        }
        let population = PortPopulation::new(descriptions).map_err(population_error)?;
        let members = indexed(addresses.len(), |j| family.member(&addresses[j]))?;
        let state = ModeNavigation {
            family,
            members,
            descriptions: descriptions.to_vec(),
            population,
            commit: resident.constitution.commit(),
            founded: None,
            owner: Some(resident.issuer.occurrence()),
        };
        state.admits(resident)?;
        reserve.admit(&state)?;
        Ok(state)
    }

    /// Run each prospective native member at the SAME pretarget ratio,
    /// opening, source, clock and producer Theta, through the EXISTING R.
    /// Candidate charts and Words are transient; no source or Resident advances.
    pub fn prepare_mode_read(
        &self,
        resident: &Resident,
        pending: PendingId,
        state: &ModeNavigation,
        reserve: &mut ModeNavigationReserve,
    ) -> Result<PreparedModeRead, HnnError> {
        state.admits(resident)?;
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        if slot.returned.is_some()
            || slot.return_source.is_some()
            || slot.recorded.is_some()
            || slot.ratio.commit() != resident.constitution.commit()
            || resident
                .constitution
                .ring_resonator(state.family.ring)
                .is_some()
        {
            return Err(refused(
                "native mode reads precede the actual return on their original absent-slot producer",
            ));
        }
        reserve.admit(&state)?;
        // Shared immutable producer, disjoint local charts/Words/output slots.
        // Resource reduction and refusal selection retain original index order.
        let regions = indexed(state.members.len(), |j| {
            let candidate = resident.constitution.clone().with_ring_resonator(
                &resident.field,
                state.family.ring,
                state.members[j].material().clone(),
            )?;
            let mut charts = resident.charts.clone();
            let (word, faces) =
                slot.ratio
                    .read_on(&resident.field, &candidate, &mut charts, &slot.opening)?;
            let chart = format!("{:?}", (&candidate, &charts, &faces, word.peak_bits()));
            Ok((faces, chart))
        })?;
        reserve.admit(&(state, &regions))?;
        let raw = regions.into_iter().map(|(faces, _)| faces).collect();
        let prepared = PreparedModeRead {
            pending,
            occurrence: resident.issuer.occurrence(),
            ratio: slot.ratio.clone(),
            opening: slot.opening.clone(),
            before: state.clone(),
            raw,
        };
        reserve.admit(&prepared)?;
        Ok(prepared)
    }

    /// Receive only this original issued comparison's actual target sequence.
    /// At station j, the detached receiving owner gets targets[..j], then the
    /// attained class mass. No future target contributes to that prediction.
    pub fn nominate_reached_mode(
        &self,
        resident: &Resident,
        staged: StagedId,
        prepared: PreparedModeRead,
        state: &ModeNavigation,
        reserve: &mut ModeNavigationReserve,
    ) -> Result<ModeNomination, HnnError> {
        state.admits(resident)?;
        let admitted = mutual::admit_staged_deposit(resident, staged)?;
        if state != &prepared.before
            || resident.issuer.occurrence() != prepared.occurrence
            || admitted.slot.deposit.requested_for() != Some(prepared.pending)
            || admitted.slot.deposit.producer_material() != &resident.constitution
            || admitted.arrived.comparison.ratio() != &prepared.ratio
            || admitted.arrived.opening != prepared.opening
            || admitted.arrived.recorded.is_some()
            || admitted.arrived.comparison.is_paired()
        {
            return Err(refused(
                "a nomination uses its own pretarget read, unchanged population and original actual comparison",
            ));
        }
        let targets = admitted.arrived.comparison.targets();
        let mut next = state.clone();
        let mut likelihoods = Vec::with_capacity(targets.len());
        let candidates = indexed(state.members.len(), |j| {
            resident.constitution.clone().with_ring_resonator(
                &resident.field,
                state.family.ring,
                state.members[j].material().clone(),
            )
        })?;
        for (j, &actual) in targets.iter().enumerate() {
            // Candidate receiving reads commute; actual arrivals and posterior
            // reduction remain serial in their causal station order.
            let reads = indexed(candidates.len(), |k| {
                prepared.ratio.phases().conditional_read(
                    &candidates[k],
                    prepared.ratio.address(),
                    &prepared.raw[k],
                    &targets[..j],
                )
            })?;
            reserve.admit(&(&prepared, &next, &likelihoods, &reads))?;
            let row = reads
                .into_iter()
                .map(|read| {
                    read.classes
                        .get(actual)
                        .map(|c| c.model.clone())
                        .ok_or_else(|| {
                            refused(
                                "the actual target belongs to the declared receiving class domain",
                            )
                        })
                })
                .collect::<Result<Vec<_>, HnnError>>()?;
            next.population.receive(&row).map_err(population_error)?;
            likelihoods.push(row);
        }
        let weights = (0..next.members.len())
            .map(|j| next.population.weight(j).map_err(population_error))
            .collect::<Result<Vec<_>, _>>()?;
        let selected = weights.iter().enumerate().find_map(|(j, w)| {
            weights
                .iter()
                .enumerate()
                .all(|(k, v)| j == k || w.lower > v.upper)
                .then_some(j)
        });
        let nomination = ModeNomination {
            staged,
            occurrence: prepared.occurrence,
            before: state.clone(),
            after: next,
            likelihoods,
            weights,
            selected,
        };
        reserve.admit(&nomination)?;
        Ok(nomination)
    }
}

/// The native publication and nomination state remain jointly owned through
/// capture and ACK. Native publication failure returns the unchanged population.
#[derive(Debug)]
pub struct UnpublishedModeResponse {
    pub resident: Resident,
    pub navigation: ModeNavigation,
    pub reason: HnnError,
}
#[derive(Debug)]
pub struct ModeNavigationReturn {
    pub ordinary: LocalResponseReturn<ConstitutiveResponseReading>,
    pub birth: Option<ModeBirthOutcome>,
    pub held: Option<HnnError>,
}

#[must_use = "the mode population resumes only after whole-current capture and ACK"]
#[derive(Debug)]
pub struct AwaitingModeCapture<'r> {
    native: AwaitingCapture<'r, ModeNavigationReturn>,
    navigation: ModeNavigation,
}

impl Reference {
    /// After the existing native collapse has actually released the mode and
    /// its motion, consume its inactive exterior controller in the next
    /// ordinary same-comparison publication. Capture now contains native
    /// current alone; no frozen likelihood family silently resumes later.
    #[allow(clippy::too_many_arguments)]
    pub fn retire_released_mode_current_capturable_realized<'r>(
        &'r self,
        resident: Resident,
        staged: StagedId,
        navigation: ModeNavigation,
        source: usize,
        context: CaptureContext,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        consolidate: bool,
        arithmetic: &mut dyn LocalResponseArithmetic,
    ) -> Result<
        AwaitingCapture<'r, LocalResponseReturn<ConstitutiveResponseReading>>,
        UnpublishedModeResponse,
    > {
        let retirement = navigation.retired_by_native(&resident).and_then(|retired| {
            if retired {
                Ok(())
            } else {
                Err(refused(
                    "a mode controller retires only with its actual native release",
                ))
            }
        });
        if let Err(reason) = retirement {
            return Err(UnpublishedModeResponse {
                resident,
                navigation,
                reason,
            });
        }
        match self.respond_locally_capturable_realized(
            resident,
            staged,
            source,
            context,
            law,
            audit,
            consolidate,
            arithmetic,
        ) {
            Ok(capture) => Ok(capture),
            Err(unpublished) => Err(UnpublishedModeResponse {
                resident: unpublished.resident,
                navigation,
                reason: unpublished.reason,
            }),
        }
    }

    /// Continue an already founded native mode through the SAME original
    /// comparison and ordinary full local response. The born resonator is now
    /// material; its current, carried remainders and admitted gain motion stay
    /// with the Resident. The absent-slot nomination family is held, never
    /// rerun as hypothetical replacements of an occupied ring.
    ///
    /// [agent-inferred] The exterior quotient changes only its publication
    /// commit here. Native state and that quotient remain owned until durable
    /// capture and native ACK, exactly as at the first founding.
    #[allow(clippy::too_many_arguments)]
    pub fn respond_locally_with_mode_current_capturable_realized<'r>(
        &'r self,
        mut resident: Resident,
        staged: StagedId,
        navigation: ModeNavigation,
        source: usize,
        context: CaptureContext,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        consolidate: bool,
        arithmetic: &mut dyn LocalResponseArithmetic,
        reserve: &mut ModeNavigationReserve,
    ) -> Result<AwaitingModeCapture<'r>, UnpublishedModeResponse> {
        let publication = (|| {
            navigation.admits(&resident)?;
            if navigation.founded.is_none() || !resident.field.is_source(source) {
                return Err(refused(
                    "a continuing mode capture owns an already founded mode and actual source",
                ));
            }
            let admitted = mutual::admit_staged_deposit(&resident, staged)?;
            if admitted.slot.deposit.producer_material() != &resident.constitution {
                return Err(refused(
                    "a continuing mode uses its unchanged original actual producing material",
                ));
            }
            let mut after = navigation.clone();
            after.commit = after.commit.checked_add(1).ok_or(HnnError::CountOverflow)?;
            reserve.admit(&after)?;
            let ordinary = if consolidate {
                self.respond_locally_consolidating_realized(
                    &mut resident,
                    staged,
                    law,
                    audit,
                    arithmetic,
                )?
            } else {
                self.respond_locally_realized(&mut resident, staged, law, audit, arithmetic)?
            };
            after.commit = resident.constitution.commit();
            Ok((
                after,
                ModeNavigationReturn {
                    ordinary,
                    birth: None,
                    held: None,
                },
            ))
        })();
        match publication {
            Ok((navigation, response)) => Ok(AwaitingModeCapture {
                native: AwaitingCapture::from_native_publication(
                    self, resident, response, staged, source, context,
                ),
                navigation,
            }),
            Err(reason) => Err(UnpublishedModeResponse {
                resident,
                navigation,
                reason,
            }),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn respond_locally_navigated_capturable_realized<'r>(
        &'r self,
        mut resident: Resident,
        nomination: ModeNomination,
        source: usize,
        context: CaptureContext,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        consolidate: bool,
        reserve: &mut DeclarationReserve,
        arithmetic: &mut dyn LocalResponseArithmetic,
        navigation_reserve: &mut ModeNavigationReserve,
    ) -> Result<AwaitingModeCapture<'r>, UnpublishedModeResponse> {
        let ModeNomination {
            staged,
            occurrence,
            before,
            mut after,
            selected,
            ..
        } = nomination;
        let publication = (|| {
            before.admits(&resident)?;
            // Admit the prospective exterior state before any native mutation.
            // A later commit/founded tag changes only these bounded metadata.
            let mut possible = after.clone();
            possible.commit = possible
                .commit
                .checked_add(1)
                .ok_or(HnnError::CountOverflow)?;
            possible.founded = selected;
            navigation_reserve.admit(&possible)?;
            if occurrence != resident.issuer.occurrence() || !resident.field.is_source(source) {
                return Err(refused(
                    "mode publication belongs to its original live occurrence and source",
                ));
            }
            let admitted = mutual::admit_staged_deposit(&resident, staged)?;
            if admitted.slot.deposit.producer_material() != &resident.constitution {
                return Err(refused(
                    "mode publication keeps its original actual producing material",
                ));
            }
            let candidate = selected.map(|j| {
                self.reached_mode_port(&resident, staged, before.family.ring)
                    .and_then(|port| {
                        self.prepare_reached_mode(
                            &resident,
                            &port,
                            before.members[j].material().clone(),
                        )
                    })
            });
            match candidate {
                Some(Ok(candidate)) => {
                    let published = self.respond_locally_with_reached_mode_realized(
                        &mut resident,
                        &candidate,
                        law,
                        consolidate,
                        audit,
                        reserve,
                        arithmetic,
                    )?;
                    if matches!(&published.birth, ModeBirthOutcome::Admitted(_)) {
                        after.founded = selected;
                    }
                    Ok(ModeNavigationReturn {
                        ordinary: published.ordinary,
                        birth: Some(published.birth),
                        held: None,
                    })
                }
                candidate => {
                    let held = candidate.and_then(Result::err);
                    let ordinary = if consolidate {
                        self.respond_locally_consolidating_realized(
                            &mut resident,
                            staged,
                            law,
                            audit,
                            arithmetic,
                        )?
                    } else {
                        self.respond_locally_realized(
                            &mut resident,
                            staged,
                            law,
                            audit,
                            arithmetic,
                        )?
                    };
                    Ok(ModeNavigationReturn {
                        ordinary,
                        birth: None,
                        held,
                    })
                }
            }
        })();
        match publication {
            Ok(response) => {
                after.commit = resident.constitution.commit();
                Ok(AwaitingModeCapture {
                    native: AwaitingCapture::from_native_publication(
                        self, resident, response, staged, source, context,
                    ),
                    navigation: after,
                })
            }
            Err(reason) => Err(UnpublishedModeResponse {
                resident,
                navigation: before,
                reason,
            }),
        }
    }
}

/// One complete capture, including the additional exterior nomination current.
/// A cold restore reconstructs this fixed family; it grants no old handle authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModeNavigationImage {
    native: PublicationImage,
    navigation: ModeNavigation,
}
impl ModeNavigationImage {
    pub fn native(&self) -> &PublicationImage {
        &self.native
    }
    pub fn navigation(&self) -> &ModeNavigation {
        &self.navigation
    }
    pub fn restore(
        &self,
        reference: &Reference,
        field: &Field,
        current: &Current,
        opening: Constitution,
        reserve: &mut ModeNavigationReserve,
    ) -> Result<(Resident, ModeNavigation), HnnError> {
        if self.native.stage() != PublicationStage::Learned
            || self.native.commit() != self.navigation.commit
        {
            return Err(refused(
                "the complete mode capture has one learned publication commit",
            ));
        }
        let resident = self.native.restore(reference, field, current, opening)?;
        // The complete record was parsed as one integrity-checked envelope;
        // its native constructor supplies the fresh issuer. No old handle or
        // a separately supplied same-commit Resident can rebind this current.
        let mut navigation = self.navigation.clone();
        navigation.owner = Some(resident.issuer.occurrence());
        navigation.admits(&resident)?;
        reserve.admit(&navigation)?;
        Ok((resident, navigation))
    }
}

impl AwaitingModeCapture<'_> {
    pub fn image(&self) -> Result<ModeNavigationImage, HnnError> {
        Ok(ModeNavigationImage {
            native: self.native.image()?,
            navigation: self.navigation.clone(),
        })
    }
}

#[derive(Debug)]
pub struct ModeCaptureFailure<'r, E> {
    native: CaptureFailure<'r, ModeNavigationReturn, E>,
    navigation: ModeNavigation,
}
impl<'r, E> ModeCaptureFailure<'r, E> {
    pub fn error(&self) -> &CaptureError<E> {
        self.native.error()
    }
    pub fn retry(self) -> AwaitingModeCapture<'r> {
        AwaitingModeCapture {
            native: self.native.retry(),
            navigation: self.navigation,
        }
    }
}
#[must_use = "the complete mode capture still owes its native acknowledgment"]
#[derive(Debug)]
pub struct CapturedModePublication {
    native: CapturedPublication<ModeNavigationReturn>,
    navigation: ModeNavigation,
}
#[derive(Debug)]
pub struct ModeAcknowledgmentFailure<E> {
    native: AcknowledgmentFailure<ModeNavigationReturn, E>,
    navigation: ModeNavigation,
}
impl<E> ModeAcknowledgmentFailure<E> {
    pub fn error(&self) -> &E {
        self.native.error()
    }
    pub fn retry(self) -> CapturedModePublication {
        CapturedModePublication {
            native: self.native.retry(),
            navigation: self.navigation,
        }
    }
}
impl<'r> AwaitingModeCapture<'r> {
    pub fn try_capture<E>(
        self,
        sink: impl FnOnce(&ModeNavigationImage) -> Result<(), E>,
    ) -> Result<CapturedModePublication, ModeCaptureFailure<'r, E>> {
        let navigation = self.navigation;
        match self.native.try_capture(|native| {
            sink(&ModeNavigationImage {
                native: native.clone(),
                navigation: navigation.clone(),
            })
        }) {
            Ok(native) => Ok(CapturedModePublication { native, navigation }),
            Err(native) => Err(ModeCaptureFailure { native, navigation }),
        }
    }
}
impl CapturedModePublication {
    pub fn acknowledge<E>(
        self,
        ack: impl FnOnce(&ModeNavigationImage) -> Result<(), E>,
    ) -> Result<
        (
            Resident,
            ModeNavigation,
            ModeNavigationReturn,
            LearningAcknowledgment,
        ),
        ModeAcknowledgmentFailure<E>,
    > {
        let navigation = self.navigation;
        match self.native.acknowledge(|native| {
            ack(&ModeNavigationImage {
                native: native.clone(),
                navigation: navigation.clone(),
            })
        }) {
            Ok((resident, response, ack)) => Ok((resident, navigation, response, ack)),
            Err(native) => Err(ModeAcknowledgmentFailure { native, navigation }),
        }
    }
}

impl fmt::Display for ModeNavigationImage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = &self.navigation;
        let c = &n.family;
        use std::fmt::Write;
        let mut body = format!(
            "native-mode-current 2\nfamily {} {} {} {} {} {}\ncommit {}\nfounded {}\nmembers {}\n",
            c.ring,
            c.width,
            c.capacity,
            c.dissipation,
            c.admittance,
            c.hop,
            n.commit,
            n.founded.map_or_else(|| "-".into(), |j| j.to_string()),
            n.members.len()
        );
        for (member, description) in n.members.iter().zip(&n.descriptions) {
            writeln!(&mut body, "{} {description}", member.tangent())?;
        }
        let mut population = String::new();
        n.population.reading().write(&mut population);
        write!(&mut body, "{population}{}", self.native)?;
        // Reuse the native exact length/residue integrity owner. It covers
        // BOTH the exterior quotient and complete native image in one record;
        // this is corruption detection, not cryptographic authentication.
        let residue = crate::hnn::constitution::text_residue(&body);
        write!(f, "{body}mode-check {} {residue}\nmode-end\n", body.len())
    }
}

impl FromStr for ModeNavigationImage {
    type Err = HnnError;
    fn from_str(text: &str) -> Result<Self, HnnError> {
        // Keep the original byte suffix: the native codec admits its exact
        // byte count, including its final newline. No normalized rejoining.
        let bad = || refused("a complete exact typed native-mode current");
        let (body, check) = text.rsplit_once("mode-check ").ok_or_else(bad)?;
        let check = check.strip_suffix("\nmode-end\n").ok_or_else(bad)?;
        let check = check.split_whitespace().collect::<Vec<_>>();
        if check.len() != 2
            || check[0].parse::<usize>().ok() != Some(body.len())
            || check[1].parse::<u128>().ok() != Some(crate::hnn::constitution::text_residue(body))
        {
            return Err(bad());
        }
        let mut rest = body;
        let mut lines = std::iter::from_fn(|| {
            let (line, tail) = rest.split_once('\n')?;
            rest = tail;
            Some(line)
        });
        if lines.next() != Some("native-mode-current 2") {
            return Err(bad());
        }
        let header = lines
            .next()
            .ok_or_else(bad)?
            .split_whitespace()
            .collect::<Vec<_>>();
        let ["family", ring, width, c, d, y, h] = header.as_slice() else {
            return Err(bad());
        };
        let family = CayleyModeFamily {
            ring: ring.parse().map_err(|_| bad())?,
            width: width.parse().map_err(|_| bad())?,
            capacity: c.parse().map_err(|_| bad())?,
            dissipation: d.parse().map_err(|_| bad())?,
            admittance: y.parse().map_err(|_| bad())?,
            hop: h.parse().map_err(|_| bad())?,
        };
        // Reuse the same native material validation as an independently declared family.
        let identity = ExactRatMatrix::identity(family.width)?;
        let declaration = crate::hnn::ring::ResonatorMaterial::new(
            identity.scaled(&family.capacity),
            identity.clone(),
            identity.scaled(&family.dissipation),
            None,
        )?;
        if CayleyModeFamily::inherited(
            family.ring,
            &declaration,
            family.admittance.clone(),
            family.hop.clone(),
        )? != family
        {
            return Err(bad());
        }
        let commit = lines
            .next()
            .and_then(|s| s.strip_prefix("commit "))
            .ok_or_else(bad)?
            .parse()
            .map_err(|_| bad())?;
        let founded = match lines
            .next()
            .and_then(|s| s.strip_prefix("founded "))
            .ok_or_else(bad)?
        {
            "-" => None,
            j => Some(j.parse::<usize>().map_err(|_| bad())?),
        };
        let count: usize = lines
            .next()
            .and_then(|s| s.strip_prefix("members "))
            .ok_or_else(bad)?
            .parse()
            .map_err(|_| bad())?;
        let mut members = Vec::new();
        let mut descriptions = Vec::new();
        for _ in 0..count {
            let words = lines
                .next()
                .ok_or_else(bad)?
                .split_whitespace()
                .collect::<Vec<_>>();
            let [t, description] = words.as_slice() else {
                return Err(bad());
            };
            let t: Rat = t.parse().map_err(|_| bad())?;
            let address = LockAddress::from_ratio(t.numer(), t.denom()).map_err(|_| bad())?;
            if members
                .iter()
                .any(|m: &CayleyModeMember| m.address() == &address)
            {
                return Err(bad());
            }
            members.push(family.member(&address)?);
            descriptions.push(description.parse().map_err(|_| bad())?);
        }
        let reading = PortReading::read(&mut lines).map_err(|_| bad())?;
        let population = PortPopulation::new(&descriptions)
            .map_err(population_error)?
            .with_reading(&reading)
            .map_err(population_error)?;
        drop(lines);
        let native = rest.parse::<PublicationImage>()?;
        if native.stage() != PublicationStage::Learned
            || native.commit() != commit
            || founded.is_some_and(|j| j >= members.len())
        {
            return Err(bad());
        }
        Ok(Self {
            native,
            navigation: ModeNavigation {
                family,
                members,
                descriptions,
                population,
                commit,
                founded,
                owner: None,
            },
        })
    }
}

#[cfg(test)]
mod tests;
