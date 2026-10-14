//! Sparse observed packet regions answered to their actual native contact occurrence.
//!
//! The common comparison Issuance/Return/Witness owns provenance. Its producer here is the actual
//! transient HeldRun by shared identity, not a Current, commit stamp or an equal response matrix.
//! The issuer owns the Word and run together. Rides, actual pressures, recording port/clock,
//! opening and absolute receiving stations are checked before issuance and again before comparison.
//! Receiver-frame binding of a target region is a separate check, not native producer authority.
//! This first consuming scope has an empty symbolic boundary; it does not weaken the existing
//! nonempty station-source clock guards and does not perform resident packet ingress.

use super::*;
use std::sync::Arc;
use crate::hnn::encoding::Encoded;
use crate::hnn::ratio::FramedTargetRegion;
use crate::hnn::receiving::ReceivingPhases;
use crate::receiver::reception::comparison::{
    Issuance, IssuanceReturn, IssuanceWitness, Provenance,
    check_publication, check_witnessed_publication,
};
use num_bigint::BigUint;

/// Identity of the actual transient native run. No public constructor or value-based identity.
#[derive(Clone, Debug)]
pub struct NativeContactProducer {
    run: Arc<gain::HeldRun>,
}

impl Provenance for NativeContactProducer {
    fn same(&self, other: &Self) -> bool { Arc::ptr_eq(&self.run, &other.run) }
}

/// Actual native declaration, separately from the target's receiver frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeContactDeclaration {
    receiver: crate::hnn::field::ReceiverDeclaration,
    recording: Option<(usize, usize, Option<Lattice>)>,
    input_kind: Option<crate::hnn::word::RecordingInputKind>,
}

impl NativeContactDeclaration {
    pub fn receiver(&self) -> &crate::hnn::field::ReceiverDeclaration { &self.receiver }

    pub fn recording(&self) -> Option<(usize, usize, Option<Lattice>)> { self.recording }
    pub fn input_kind(&self) -> Option<crate::hnn::word::RecordingInputKind> { self.input_kind }
}

/// One complete producing Word's actual clocks and pressure extent. This bounded transient input
/// binding is released with comparison/publication; it is not material retention or motion history.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeContactScope {
    current: Current,
    opened_at: usize,
    end_tick: usize,
    station_ticks: Vec<usize>,
    recording: Option<RecordingCarry>,
    inputs: Option<Vec<crate::hnn::word::RecordedTick>>,
    section: Option<crate::hnn::word::realization::SectionCirculation>,
    pressures: Option<Vec<(usize, Rat)>>,
}

impl NativeContactScope {
    pub fn current(&self) -> &Current { &self.current }
    pub fn opened_at(&self) -> usize { self.opened_at }
    pub fn end_tick(&self) -> usize { self.end_tick }
    pub fn station_ticks(&self) -> &[usize] { &self.station_ticks }
    pub fn recording(&self) -> Option<&RecordingCarry> { self.recording.as_ref() }
    /// Actual supplied pressure only; a matched free span carries no supplied samples.
    pub fn pressures(&self) -> Option<&[(usize, Rat)]> { self.pressures.as_deref() }
    /// Individual receipts when actually kept; an aggregate section exposes its fold below.
    pub fn inputs(&self) -> Option<&[crate::hnn::word::RecordedTick]> { self.inputs.as_deref() }
    pub fn section(&self) -> Option<&crate::hnn::word::realization::SectionCirculation> {
        self.section.as_ref()
    }
    pub fn free_ticks(&self) -> Option<std::ops::Range<usize>> {
        let free=self.inputs.as_ref().is_some_and(|ticks| !ticks.is_empty() && ticks.iter().all(|tick|
            tick.kind == crate::hnn::word::RecordingInputKind::FreeTermination))
            || self.section.as_ref().is_some_and(|section|
                section.kind==crate::hnn::word::RecordingInputKind::FreeTermination);
        free.then_some(self.opened_at..self.end_tick)
    }
}

type NativeIssuance = Issuance<NativeContactProducer, Encoded, NativeContactDeclaration, NativeContactScope>;
type NativeWitness = IssuanceWitness<NativeContactProducer, Encoded, NativeContactDeclaration, NativeContactScope>;

#[derive(Debug)]
struct ObservedRegion<'f> {
    region: FramedTargetRegion<'f>,
    compared: Vec<bool>,
}

/// A boundary answer to one exact native issuance; neither Clone nor publicly constructible.
#[derive(Debug)]
pub struct ContactRegionAnswer<'f> {
    answered: IssuanceReturn<NativeContactProducer, Encoded, NativeContactDeclaration,
        NativeContactScope, ObservedRegion<'f>>,
}

/// The actual Word and live run issuing a boundary observation. Owning the Word ensures that the
/// answer is consumed once. An equal replacement issuance or equal-valued run confers no authority.
pub struct ContactRegionIssuance<'c> {
    word: Word<'c>,
    producer: NativeContactProducer,
    issued: NativeIssuance,
    receiver: usize,
    opened: Vec<EndChange>,
}

fn native_scope(
    word: &Word<'_>, run: &gain::HeldRun, opened: &[EndChange], receiver: usize, chart: &Encoded,
) -> Result<(NativeContactDeclaration, NativeContactScope), HnnError> {
    if !chart.is_empty() {
        return refuse("the first native packet-region consumer has an empty symbolic source boundary");
    }
    word.field.admit(chart)?;
    let (theta, current, _, _) = word.native_source.as_ref().ok_or(HnnError::Unadmitted {
        reason: "a packet-region issuance consumes a native source-bound Word",
    })?;
    if !run.binds(word, opened) {
        return refuse("a packet-region issuance keeps its actual Word, pressures, held opening and live run");
    }
    let declaration = word.field.receivers().get(receiver).ok_or(HnnError::Shape {
        what: "the packet region's actual native receiver", expected: word.field.receivers().len(), found: receiver,
    })?;
    let phases = ReceivingPhases::declare(word.field, theta, current, declaration)?;
    let station_ticks = phases.epochs().map(|tick|
        word.opened_at().checked_add(tick).ok_or(HnnError::CountOverflow)
    ).collect::<Result<Vec<_>, _>>()?;
    let response = run.response();
    let end_tick = word.opened_at().checked_add(word.ticks()).ok_or(HnnError::CountOverflow)?;
    // This checks the actual complete-hop end, including the recording's unchanged port clock.
    let cut = word.contact_cut()?;
    if cut.next_tick() != end_tick
        || response.producing_commit != theta.commit() || response.current != *current
        || response.opened_at != word.opened_at() || response.receiver != declaration.ring
        || response.station_ticks != station_ticks || run.station_anchors().len() != declaration.aperture
    {
        return refuse("a packet-region issuance keeps its actual declaration and absolute station/end clocks");
    }
    let recording = if word.is_recorded() { Some(word.recording_carry()?) } else { None };
    let binding=word.recording.as_ref().map(super::super::recording::RecordedInputBinding::of).transpose()?;
    let (inputs,section,pressures)=match binding {
        None=>(None,None,None),
        Some(super::super::recording::RecordedInputBinding::Ticks(ticks))=>{
            let pressures=word.recording.as_ref()
                .filter(|bound|bound.kind==crate::hnn::word::RecordingInputKind::SuppliedPressure)
                .map(|_|ticks.iter().map(|tick|(tick.tick,tick.incident.clone())).collect());
            (Some(ticks),None,pressures)
        },
        Some(super::super::recording::RecordedInputBinding::Section {input,circulation})=>{
            if circulation.count!=word.ticks() || circulation.first_tick!=word.opened_at()
                || circulation.last.tick.checked_add(1)!=Some(end_tick) || !circulation.closes() {
                return refuse("native region binding keeps the actual complete section input and circulation clocks");
            }
            let pressures=match input {
                super::super::realization::SectionDrive::Supplied(xs)=>{
                    if xs.len()!=word.ticks() { return refuse("the declared section pressure extent is complete"); }
                    Some(xs.into_iter().enumerate().map(|(i,a)|(word.opened_at()+i,a)).collect())
                },
                super::super::realization::SectionDrive::FreeTermination=>None,
            };
            (None,Some(circulation),pressures)
        },
    };
    if let Some(bound) = &word.recording {
        if bound.section.is_none() && (bound.ticks.len() != word.ticks() || bound.ticks.iter().enumerate().any(|(index, tick)|
            tick.tick != word.opened_at() + index || tick.ring != bound.ring
                || tick.coordinate != bound.coordinate || tick.kind != bound.kind
                || (tick.kind == crate::hnn::word::RecordingInputKind::FreeTermination
                    && !tick.incident.is_zero())))
        {
            return refuse("native region binding keeps every actual declared boundary input kind and clock");
        }
    }
    Ok((NativeContactDeclaration { receiver: declaration.clone(), recording: word.recording.as_ref()
            .map(|recording| (recording.ring, recording.coordinate, recording.lattice)),
            input_kind: word.recording_input_kind() },
        NativeContactScope { current: current.clone(), opened_at: word.opened_at(), end_tick,
            station_ticks, recording, inputs, section, pressures }))
}

impl<'c> Word<'c> {
    /// Issue from this actual Word/run pair after its blind physical boundary exists. The native
    /// wrapper supplies its own complete cell-free producing chart, never a target to the forward.
    pub(crate) fn issue_contact_region(
        self, receiver: usize, chart: &Encoded, opened: Vec<EndChange>, run: gain::HeldRun,
    ) -> Result<ContactRegionIssuance<'c>, HnnError> {
        let (declaration, scope) = native_scope(&self, &run, &opened, receiver, chart)?;
        let producer = NativeContactProducer { run: Arc::new(run) };
        let issued = Issuance::issue(producer.clone(), chart.clone(), declaration,
            BigUint::from(self.opened_at()), scope);
        Ok(ContactRegionIssuance { word: self, producer, issued, receiver, opened })
    }
}

impl<'c> ContactRegionIssuance<'c> {
    pub fn declaration(&self) -> &NativeContactDeclaration { self.issued.declaration() }
    pub fn scope(&self) -> &NativeContactScope { self.issued.payload() }

    /// Answer this exact issuance with an observed target region. Shape/chart/frame checks are
    /// independent of numerical scoring, and do not ingest or reset a source. Masks select only
    /// actual Some observations; absent tail stations have no target class or phase.
    pub fn answer<'f>(
        &self, region: FramedTargetRegion<'f>, compared: Vec<bool>,
    ) -> Result<ContactRegionAnswer<'f>, HnnError> {
        region.admit_receiver_frame(self.word.field, &self.scope().current, self.declaration().receiver())?;
        if region.packet().part(0..0)? != *self.issued.chart()
            || compared.len() != self.declaration().receiver.aperture
            || region.observations().iter().zip(&compared)
                .any(|(observed, &compare)| compare && observed.is_none())
        {
            return refuse("a packet-region answer keeps its issuing chart and actual observed partition");
        }
        Ok(ContactRegionAnswer { answered: self.issued.answering(ObservedRegion { region, compared }) })
    }

    /// Consume one answered issuance through the actual native station response. All three
    /// returns use the same sparse covector: total=H_A^T g_A, mu_open=H_open^T g_A,
    /// carried_i=<mu_open,J_open_i>, current_i=total_i-carried_i. Actual receiving normal samples
    /// and reached station clocks use those same Some+mask rows. No phantom tail phase is made.
    pub(crate) fn compare_contacts_held_region(
        self, held: &HeldContactVariation, answer: ContactRegionAnswer<'_>, reading: VariationReading,
    ) -> Result<IssuedHeldContactComparison, HnnError> {
        if !answer.answered.answers(&self.issued) || !self.issued.issued_by(&self.producer) {
            return refuse("the native packet-region answer answers this exact actual run issuance");
        }
        check_publication(&answer.answered, &self.producer, self.issued.chart())
            .map_err(|reason| HnnError::Unadmitted { reason })?;
        let (declaration, scope) = native_scope(&self.word, &self.producer.run,
            &self.opened, self.receiver, self.issued.chart())?;
        if &declaration != self.issued.declaration() || &scope != self.scope()
            || self.issued.opened() != &BigUint::from(scope.opened_at)
            || reading.next_tick != scope.end_tick
        {
            return refuse("the native packet-region comparison keeps its actual opening, input and end scope");
        }
        let observed = answer.answered.payload();
        let witness = self.issued.witness();
        let chart = self.issued.chart().clone();
        let (field, current, source) = {
            let (_, current, source, _) = self.word.native_source.as_ref().expect("native scope admitted");
            (self.word.field.clone(), current.clone(), source.clone())
        };
        let comparison = self.word.compare_contacts_held_with(self.receiver, held,
            &self.opened, &self.producer.run, reading, |field, current, phases, faces| {
                observed.region.admit_receiver_frame(field, current, declaration.receiver())?;
                if phases.ring() != declaration.receiver.ring {
                    return refuse("the sparse ratio uses the issuance's actual receiving ring");
                }
                HolonRatio::compare_region(faces, &observed.region, &observed.compared)
            })?;
        Ok(IssuedHeldContactComparison { comparison, witness, issued: Some(self.issued), producer: self.producer,
            chart, field, current, source })
    }
}

/// The compared return and its common issuance witness, kept sealed until publication is taken.
pub struct IssuedHeldContactComparison {
    comparison: HeldContactComparison,
    witness: NativeWitness,
    issued: Option<NativeIssuance>,
    producer: NativeContactProducer,
    chart: Encoded,
    field: Field,
    current: Current,
    source: Arc<SourceMoment>,
}

impl IssuedHeldContactComparison {
    pub fn comparison(&self) -> &HeldContactComparison { &self.comparison }

    /// Extract publication only with its exact issuance witness and actual native source. A
    /// second take has no reaction. Dropping it performs no material change.
    pub(crate) fn take_reaction(&mut self) -> Option<RegionContactReaction> {
        self.comparison.reaction.take().map(|(cut, deposit)| RegionContactReaction {
            cut, deposit, witness: self.witness.clone(),
            issued: self.issued.take().expect("one actual issuance accompanies its one reaction"),
            producer: self.producer.clone(),
            chart: self.chart.clone(), field: self.field.clone(), current: self.current.clone(),
            source: self.source.clone(),
        })
    }

    /// Old receipt shape, with no unsealed publication authority. An untaken reaction is dropped;
    /// only take_reaction carries it together with its witness to actual publication.
    pub(crate) fn into_comparison(mut self) -> HeldContactComparison {
        self.comparison.reaction = None;
        self.comparison
    }
}

/// One actual source-bound cut/deposit, carrying the common witness into a later publication call.
/// Neither Clone nor constructible outside this owner. No caller can substitute another cut.
pub struct RegionContactReaction {
    cut: ContactCut,
    deposit: Deposit,
    witness: NativeWitness,
    issued: NativeIssuance,
    producer: NativeContactProducer,
    chart: Encoded,
    field: Field,
    current: Current,
    source: Arc<SourceMoment>,
}

impl RegionContactReaction {
    /// Check the witness at actual publication, then consume the actual native cut. The returned
    /// deposit is the same comparison's; the source is the issuing native source by identity.
    pub(crate) fn continue_deposited<'c>(
        self, field: &'c Field, current: &Current, charts: &mut Charts,
    ) -> Result<(Constitution, super::super::continuation::Continued<'c>, Deposit), HnnError> {
        check_witnessed_publication(&self.witness, &self.producer, &self.chart)
            .map_err(|reason| HnnError::Unadmitted { reason })?;
        if !self.witness.witnesses(&self.issued) || !self.issued.issued_by(&self.producer) {
            return refuse("the region publication carries the exact issuance witnessed by its actual cut");
        }
        if !self.cut.matches_station_execution(self.producer.run.execution_witness()) {
            return refuse("the region cut keeps its actual pre-execution Word/run issuance");
        }
        if field != &self.field || current != &self.current {
            return refuse("the region publication keeps its actual native field and Current");
        }
        let (material, returned) = self.cut.continue_deposited(field, current, &self.source,
            &self.deposit, charts)?;
        Ok((material, returned, self.deposit))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::constitution::CAMPAIGN_ONE_BUDGET;
    use crate::hnn::ratio::PacketPhaseCursor;
    use crate::hnn::tests::support::encoded;
    use crate::hnn::wave::MatchedWave;
    use crate::ratio::{integer, rat};

    fn budget(word: &Word<'_>, phases: &ReceivingPhases, words: usize) -> VariationBudget {
        let coordinates: usize = (0..word.field.contacts().len()).map(|contact|
            factors(&word.native_source.as_ref().unwrap().0, contact).iter()
                .map(|factor| factor.rows() * factor.columns()).sum::<usize>()).sum();
        let states = values(&word.change().unwrap()).count();
        VariationBudget {
            ratios: (coordinates * states).max((coordinates + states) * phases.aperture() * 2 * word.field.alphabet()),
            bits: CAMPAIGN_ONE_BUDGET * (words * phases.junction_steps()) as u64,
            column_ticks: (coordinates + states) * words * phases.junction_steps(),
        }
    }

    fn run<'c>(
        field: &'c Field, theta: &Constitution, current: &Current, source: Arc<SourceMoment>, pressure: Rat,
    ) -> (Word<'c>, HeldContactVariation, Vec<EndChange>, gain::HeldRun, VariationReading) {
        let mut word = super::super::recorded_lattice_tests::word(field, theta, current);
        word.native_source.as_mut().unwrap().2 = source;
        let phases = ReceivingPhases::declare(field, theta, current, &field.receivers()[0]).unwrap();
        let held = HeldContactVariation::begin_on_word(&word, budget(&word, &phases, 2),
            ContactVariationAction::RealizedFactorTranslation).unwrap();
        let opened = held.opened(&word).unwrap();
        let port = word.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(port.admittance().clone(), port.hop().clone(),
            vec![pressure; phases.junction_steps()]).unwrap();
        let (next, run) = held.run_recorded_with_station_response(&mut word, &opened,
            &phases, held.station_response_budget(), &wave, 0).unwrap();
        (word, held, opened, run, next.reading().clone())
    }

    #[test]
    fn native_region_sparse_tail_returns_the_independent_two_word_transpose() {
        let (field, theta, current) = super::super::recorded_lattice_tests::fixture();
        let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let ticks = phases.junction_steps();
        let mut first = super::super::recorded_lattice_tests::word(&field, &theta, &current);
        let held = HeldContactVariation::begin_on_word(&first, budget(&first, &phases, 2),
            ContactVariationAction::RealizedFactorTranslation).unwrap();
        let port = first.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(port.admittance().clone(), port.hop().clone(),
            (0..2*ticks).map(|n| rat((3*n as i64)%7 - 3, 8)).collect()).unwrap();
        let opened_first = held.opened(&first).unwrap();
        let held = held.run_recorded_live(&mut first, &wave, 0, ticks, &opened_first,
            |_, _| Ok(())).unwrap();
        let carry = first.reception_end().unwrap();
        let recording = first.recording_carry().unwrap();
        let nothing = carry.change.storage.iter().map(|wave| zeros(wave.len())).collect::<Vec<_>>();
        let mut second = Word::continuing_recorded(&field, first.operands.clone(),
            &carry.change, &nothing, &recording).unwrap();
        second.native_source = first.native_source.clone();
        let opened_second = held.opened(&second).unwrap();
        let (next, run) = held.run_recorded_with_station_response(&mut second, &opened_second,
            &phases, held.station_response_budget(), &wave, ticks).unwrap();
        let delivered = encoded(&field, &[1, 0, 1]);
        let chart = delivered.part(0..0).unwrap();
        let mut cursor = PacketPhaseCursor::open(&field, &delivered, &current, &field.receivers()[0]).unwrap();
        cursor.next_region(&field, &current, &field.receivers()[0]).unwrap().unwrap();
        let tail = cursor.next_region(&field, &current, &field.receivers()[0]).unwrap().unwrap();
        assert_eq!(tail.occurrences(), 2..3);
        let (_, faces) = second.contact_receiving_on(0, Some(run.station_anchors())).unwrap();
        let ratio = HolonRatio::compare_region(faces, &tail, &[true, false]).unwrap();
        let covector = ratio.covector().unwrap();
        assert!(covector.logits()[1].iter().all(Zero::is_zero));
        let g = covector.logits().concat();
        // Independent explicit matrix reads, not the pullback/costate methods under test.
        let total_matrix = run.response().matrix.transpose().unwrap().apply(&g).unwrap();
        let opening_matrix = run.response().opening_matrix().transpose().unwrap().apply(&g).unwrap();
        let carried_matrix: Vec<Rat> = opened_second.iter().map(|column|
            values(column).zip(&opening_matrix).map(|(x, mu)| x * mu).sum()).collect();
        let map_t = theta.receiving_map(phases.ring()).unwrap().transpose().unwrap();
        let station = |t: usize| field.ring(phases.ring()).rotate(
            &map_t.apply(&covector.logits()[t - phases.first_epoch()]).unwrap(),
            &-current.lift()[phases.ring()].clone());
        // Independent reverse forcing over actual bounded test records, conditional on the actual
        // recorded port and executed coefficients. Production retains neither Word history.
        let reverse = |word: &Word<'_>, mut dual: EndChange, observed: bool| {
            let ops = word.operands.clone().unsplit().unwrap();
            let mut gradient = vec![Rat::zero(); held.coordinates().len()];
            for t in (0..word.ticks()).rev() {
                let tick = word.executed_at(t);
                let injection = (observed && t >= phases.first_epoch()
                    && t <= phases.last_epoch()).then(|| station(t));
                let (before, stages) = crate::hnn::prediction::physical_signed_tick_transpose(
                    &ops, &dual, tick.clock, Some(0),
                    injection.as_deref().map(|injection| (phases.ring(), injection))).unwrap();
                for (i, coordinate) in held.coordinates().iter().enumerate() {
                    let [dc, dk, dd] = coordinate_forms(&field, &theta, coordinate).unwrap();
                    let [u, w] = &tick.contact_states[coordinate.contact];
                    let omega = &tick.contact_midpoints[coordinate.contact];
                    let h = ops.step();
                    let forcing = sub(&sub(
                        &dc.apply(&sub(w, omega)).unwrap().iter().map(|x| x * integer(2)).collect::<Vec<_>>(),
                        &dd.apply(omega).unwrap().iter().map(|x| h * x).collect::<Vec<_>>()),
                        &dk.apply(&add(u, &omega.iter().map(|x| h*x/integer(2))
                            .collect::<Vec<_>>())).unwrap().iter().map(|x| h*x).collect::<Vec<_>>());
                    gradient[i] += dot(&stages.transits[coordinate.contact], &forcing);
                }
                dual = before;
            }
            (dual, gradient)
        };
        let (second_opening, current_reverse) = reverse(&second, zeroed(&second.change().unwrap()), true);
        assert_eq!(values(&second_opening).cloned().collect::<Vec<_>>(), opening_matrix);
        let (_, carried_reverse) = reverse(&first, second_opening, false);
        assert_eq!(carried_reverse, carried_matrix);
        assert_eq!(add(&current_reverse, &carried_reverse), total_matrix);
        assert!(current_reverse.iter().any(|x| !x.is_zero()), "the current sparse tail return is nonzero");
        assert!(carried_reverse.iter().any(|x| !x.is_zero()), "the earlier pressure reaches the sparse tail comparison");
        let anchors = run.station_anchors().to_vec();
        let issued = second.issue_contact_region(0, &chart, opened_second, run).unwrap();
        assert_eq!(issued.scope().opened_at(), ticks);
        assert_eq!(issued.scope().end_tick(), 2*ticks);
        let answer = issued.answer(tail, vec![true, false]).unwrap();
        let mut compared = issued.compare_contacts_held_region(&held, answer, next.reading().clone()).unwrap();
        assert_eq!(compared.comparison().ratio, ratio);
        assert_eq!(compared.comparison().total, total_matrix);
        assert_eq!(compared.comparison().within_word, current_reverse);
        assert_eq!(compared.comparison().carried, carried_reverse);
        assert_eq!(compared.comparison().receiving_stations, vec![0]);
        let reaction = compared.take_reaction().expect("same sparse comparison has a reached material return");
        assert!(compared.take_reaction().is_none());
        for sample in &reaction.deposit.linear()[0].samples {
            assert_eq!(sample.feature, field.ring(phases.ring()).rotate(&anchors[0], &current.lift()[phases.ring()]));
            assert_eq!(sample.covector, covector.logits()[0].iter().map(|value| -value).collect::<Vec<_>>());
        }
        assert!(compared.into_comparison().reaction.is_none());
        drop(reaction);
    }

    #[test]
    fn native_region_issuance_refuses_equal_replacement_and_foreign_actual_pressure() {
        let (field, theta, current) = super::super::recorded_lattice_tests::fixture();
        let source = Arc::new(SourceMoment::open(&field, &current));
        let delivered = encoded(&field, &[1]);
        let chart = delivered.part(0..0).unwrap();
        let mut cursor = PacketPhaseCursor::open(&field, &delivered, &current, &field.receivers()[0]).unwrap();
        let region = cursor.next_region(&field, &current, &field.receivers()[0]).unwrap().unwrap();
        let (word, held, opened, held_run, reading) = run(&field, &theta, &current, source.clone(), rat(3, 8));
        let issued = word.issue_contact_region(0, &chart, opened, held_run).unwrap();
        // A byte-for-byte equal scope/chart under the SAME actual producer is a new issuance.
        let replacement = Issuance::issue(issued.producer.clone(), issued.issued.chart().clone(),
            issued.issued.declaration().clone(), issued.issued.opened().clone(), issued.scope().clone());
        let answer = ContactRegionAnswer { answered: replacement.answering(ObservedRegion {
            region, compared: vec![true, false],
        }) };
        assert!(issued.compare_contacts_held_region(&held, answer, reading).is_err());
        let (original, _, opened, actual_run, _) = run(&field, &theta, &current, source.clone(), rat(3, 8));
        let (foreign, _, _, _, _) = run(&field, &theta, &current, source.clone(), rat(-1, 4));
        assert_eq!(original.native_source.as_ref().unwrap().1, foreign.native_source.as_ref().unwrap().1);
        assert_eq!(original.opened_at(), foreign.opened_at());
        assert!(foreign.issue_contact_region(0, &chart, opened, actual_run).is_err(),
            "equal frame/commit/clock does not replace the actual consumed pressure");
        let (original, _, opened, actual_run, _) = run(&field, &theta, &current, source, rat(3, 8));
        let carry = original.reception_end().unwrap();
        let recording = original.recording_carry().unwrap();
        let nothing = carry.change.storage.iter().map(|wave| zeros(wave.len())).collect::<Vec<_>>();
        let mut later = Word::continuing_recorded(&field, original.operands.clone(),
            &carry.change, &nothing, &recording).unwrap();
        later.native_source = original.native_source.clone();
        assert_eq!(original.native_source.as_ref().unwrap().1, later.native_source.as_ref().unwrap().1);
        assert_ne!(original.opened_at(), later.opened_at());
        assert!(later.issue_contact_region(0, &chart, opened, actual_run).is_err(),
            "the actual recording/opening clock is independent of equal Current values");
    }

    #[test]
    fn native_region_answer_and_publication_keep_frame_chart_and_exact_witness() {
        let (field, theta, current) = super::super::recorded_lattice_tests::fixture();
        let delivered = encoded(&field, &[1]);
        let chart = delivered.part(0..0).unwrap();
        let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let ticks = phases.junction_steps();
        let mut first = super::super::recorded_lattice_tests::word(&field, &theta, &current);
        let held = HeldContactVariation::begin_on_word(&first, budget(&first, &phases, 2),
            ContactVariationAction::RealizedFactorTranslation).unwrap();
        let port = first.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(port.admittance().clone(), port.hop().clone(),
            vec![rat(3, 8); 2*ticks]).unwrap();
        let opened_first = held.opened(&first).unwrap();
        let held = held.run_recorded_live(&mut first, &wave, 0, ticks, &opened_first,
            |_, _| Ok(())).unwrap();
        let carry = first.reception_end().unwrap();
        let recording = first.recording_carry().unwrap();
        let nothing = carry.change.storage.iter().map(|wave| zeros(wave.len())).collect::<Vec<_>>();
        let mut word = Word::continuing_recorded(&field, first.operands.clone(),
            &carry.change, &nothing, &recording).unwrap();
        word.native_source = first.native_source.clone();
        let opened = held.opened(&word).unwrap();
        let (next, run) = held.run_recorded_with_station_response(&mut word, &opened,
            &phases, held.station_response_budget(), &wave, ticks).unwrap();
        assert!(run.station_anchors()[0].iter().any(|value| !value.is_zero()),
            "the actual later station is reached; null first-Word features remain lawful");
        let reading = next.reading().clone();
        let issued = word.issue_contact_region(0, &chart, opened, run).unwrap();
        let mut cursor = PacketPhaseCursor::open(&field, &delivered, &current, &field.receivers()[0]).unwrap();
        let wrong = Current::at(&field, vec![integer(3).to_integer(), integer(5).to_integer()]).unwrap();
        let region = cursor.next_region(&field, &wrong, &field.receivers()[0]).unwrap().unwrap();
        assert!(issued.answer(region, vec![true, false]).is_err());
        let mut cursor = PacketPhaseCursor::open(&field, &delivered, &current, &field.receivers()[0]).unwrap();
        let region = cursor.next_region(&field, &current, &field.receivers()[0]).unwrap().unwrap();
        assert!(issued.answer(region, vec![true, true]).is_err(), "None has no phantom class or phase");
        let mut cursor = PacketPhaseCursor::open(&field, &delivered, &current, &field.receivers()[0]).unwrap();
        let region = cursor.next_region(&field, &current, &field.receivers()[0]).unwrap().unwrap();
        let answer = issued.answer(region, vec![true, false]).unwrap();
        let mut compared = issued.compare_contacts_held_region(&held, answer, reading).unwrap();
        let mut reaction = compared.take_reaction().expect("an actual observer return");
        // A replacement witness even from the same actual run and equal chart/declaration cannot
        // authorize the cut that was bound to the original answered issuance.
        let replacement = Issuance::issue(reaction.producer.clone(), reaction.chart.clone(),
            reaction.issued.declaration().clone(), reaction.issued.opened().clone(),
            reaction.issued.payload().clone());
        reaction.witness = replacement.witness();
        assert!(reaction.continue_deposited(&field, &current, &mut Charts::default()).is_err());
    }

    #[test]
    fn native_region_full_comparison_equals_the_existing_full_native_return() {
        let (field, theta, current) = super::super::recorded_lattice_tests::fixture();
        let source = Arc::new(SourceMoment::open(&field, &current));
        let delivered = encoded(&field, &[1, 0]);
        let chart = delivered.part(0..0).unwrap();
        let (full_word, held, opened, full_run, reading) = run(&field, &theta, &current, source.clone(), rat(3, 8));
        let full = full_word.compare_contacts_held(0, &delivered, &[true, true], &held,
            &opened, full_run, reading).unwrap();
        let (word, held, opened, native_run, reading) = run(&field, &theta, &current, source, rat(3, 8));
        let mut cursor = PacketPhaseCursor::open(&field, &delivered, &current, &field.receivers()[0]).unwrap();
        let region = cursor.next_region(&field, &current, &field.receivers()[0]).unwrap().unwrap();
        let issued = word.issue_contact_region(0, &chart, opened, native_run).unwrap();
        let answer = issued.answer(region, vec![true, true]).unwrap();
        let region = issued.compare_contacts_held_region(&held, answer, reading).unwrap();
        assert_eq!(region.comparison().ratio, full.ratio);
        assert_eq!(region.comparison().total, full.total);
        assert_eq!(region.comparison().within_word, full.within_word);
        assert_eq!(region.comparison().carried, full.carried);
        assert_eq!(region.comparison().metric, full.metric);
        assert_eq!(region.comparison().receiving_stations, full.receiving_stations);
    }
}
