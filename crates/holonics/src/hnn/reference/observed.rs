//! Host-only, aperture-one observed continuation through the existing execution port.
//!
//! The helical pair interaction keeps its helix, pair, faces and occurrence placement;
//! cell holonomy, tube and tower laws are unchanged. For the same delivered class u and
//! placement x, comparison reads E_Θ(u,x), then ingestion reads E_Θ′(u,x). Both boundaries
//! are admitted independently: no stale producing port is reused after deposition.
//! This is a consumer composition, not another learning or retention law (Refs #73 #62).

use super::*;
use crate::hnn::encoding::observed::PairedObservation;
use crate::hnn::encoding::placement::OccurrencePlacement;
use crate::hnn::paired::PairingDeclaration;

/// Exterior evidence for the post-deposit receiving/source precision-publication interval.
/// The resident retains none of these receipts. A checked interval with no event is a complete
/// natural outcome; it is distinct from the historical fixed-precision experimental control.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::type_complexity)]
pub struct ObservedPrecisionReceipt {
    pub checked: bool,
    /// Only this comparison's actual Receiving(ring) sample features, never covectors/targets.
    pub features: Vec<Vec<Rat>>,
    pub event: Option<ReceivingPrecision>,
    pub before_commit: u64,
    pub after_commit: u64,
    pub before_exponent: u32,
    pub after_exponent: u32,
    /// Captured before ingest/close can reset the local aeon's counters.
    pub balance_before: crate::aeon::EnclosedBalance,
    pub balance_after: crate::aeon::EnclosedBalance,
    /// Source events in publication order, each bound to the preceding published material.
    pub source: Vec<SourcePrecision>,
    /// (source ring, lattice exponent); empty on the unchecked fixed-precision control.
    pub source_exponent_before: Vec<(usize, u32)>,
    pub source_exponent_after: Vec<(usize, u32)>,
    /// (source ring, [(declared offset, published pair read)]) after all cell events.
    /// Empty offset populations contribute no reading. The control derives/reads no event.
    pub pair_read_after: Vec<(usize, Vec<(usize, Vec<Rat>)>)>,
}

/// Exterior receipt for one delivered cell. The resident retains no receipt history.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservedCellReceipt {
    /// Cumulative cells in the same moment, including across joint-clock closures.
    pub cells: u64,
    pub comparison_commit: u64,
    pub ingestion_commit: u64,
    /// Actual sealed blind faces, before this observation was encoded.
    pub prediction: Faces,
    pub refine: PortReceipt,
    pub compare: PortReceipt,
    pub deposit: PortReceipt,
    pub precision: ObservedPrecisionReceipt,
    pub ingest: PortReceipt,
    pub close: Option<PortReceipt>,
    /// Exact close-reached balance; collapse may add an exchange after precision publication.
    pub closed_balance: Option<crate::aeon::EnclosedBalance>,
}

impl Reference {
    /// Historical fixed-precision experimental control for one delivered observation.
    /// The integrated observed path is [`Self::observe_cell_continuing_with_precision`].
    ///
    /// Exactly one admitted receiver is required; no selection among receivers is inferred.
    /// Call repeatedly across external chunk boundaries on the same resident. Its single
    /// moment is never discarded/reopened here, including at an aeon boundary. Its cumulative
    /// cell count enforces the field's population declared before content arrived. This is
    /// not an unbounded stream or a capacity extension. The ordinary cut/section APIs stay intact.
    ///
    /// The blind refine sees no current class or placement: it runs before the target is
    /// encoded. Admission and the empty opening before it depend only on material and pairing.
    /// A placement must describe this one occurrence and is reused verbatim at ingestion.
    ///
    /// Every refusal leaves the supplied resident unchanged. A full host clone per cell pays
    /// for this first correctness tranche; this is not a device implementation or performance
    /// strategy. Forking a resident for generation similarly owns its private state changes.
    /// This control does not derive any precision event. Contact-grain scheduling
    /// refuses rather than ignoring a requested refining configuration. Cut deadlines do not
    /// schedule this one-cell primitive. No listener serialized-resume claim is made.
    pub fn observe_cell_continuing(
        &self,
        resident: &mut Resident,
        pairing: &PairingDeclaration,
        class: usize,
        placement: Option<&OccurrencePlacement>,
    ) -> Result<ObservedCellReceipt, HnnError> {
        self.observe_cell_continuing_impl(resident, pairing, class, placement, false)
    }

    /// Compare and deposit, publish the actual receiving event, then each source port's pair-read
    /// precision event, before admitting and reencoding the same observation for the same moment.
    /// No target or placement reaches blind refine. Every event belongs to its current producer;
    /// the receiving tolerance and each source carrier's own precision bound introduce no knob.
    ///
    /// Every refusal, including a publication budget refusal or a later encode/ingest/close
    /// refusal, rolls back the whole cell. The one outer clone is published only on success.
    pub fn observe_cell_continuing_with_precision(
        &self,
        resident: &mut Resident,
        pairing: &PairingDeclaration,
        class: usize,
        placement: Option<&OccurrencePlacement>,
    ) -> Result<ObservedCellReceipt, HnnError> {
        self.observe_cell_continuing_impl(resident, pairing, class, placement, true)
    }

    fn observe_cell_continuing_impl(
        &self,
        resident: &mut Resident,
        pairing: &PairingDeclaration,
        class: usize,
        placement: Option<&OccurrencePlacement>,
        precision: bool,
    ) -> Result<ObservedCellReceipt, HnnError> {
        resident.admit_exact_current()?;
        if self.refining {
            return Err(HnnError::Unadmitted {
                reason: "contact-grain scheduling is not wired for the observed continuation consumer",
            });
        }
        if resident.moments.len() > 1 || !resident.pending.is_empty() || !resident.staged.is_empty()
        {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation requires at most one moment and consumed comparison handles",
            });
        }
        if resident.admitted.len() != 1 {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation requires one unambiguous declared receiver",
            });
        }
        let phases = resident
            .admitted
            .first()
            .cloned()
            .ok_or(HnnError::Unadmitted {
                reason: "observed continuation requires a declared receiver",
            })?;
        if phases.aperture() != 1 {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation is wired only for aperture one; no unscored tail",
            });
        }
        let received = resident
            .moments
            .values()
            .next()
            .map_or(0, SourceMoment::cells);
        if received >= resident.field.population() {
            return Err(HnnError::Unadmitted {
                reason: "the observed passage reached its predeclared finite population",
            });
        }
        let mut next = resident.clone();
        let field = next.field.clone();
        let boundary = PairedObservation::admit(&field, &next.constitution, pairing)?;
        let moment = match next.moments.keys().next().copied() {
            Some(moment) => moment,
            None => self.ingest(&mut next, None, &boundary.encode(&[])?)?.0,
        };
        let comparison_commit = next.constitution.commit();
        // No data-dependent selection, target encoding or placement step precedes this read.
        let (pending, refined) = self.refine(&mut next, &moment, &phases)?;
        let encode = |boundary: &PairedObservation| match placement {
            Some(placement) => boundary.encode_placed(&[class], placement),
            None => boundary.encode(&[class]),
        };
        let target = encode(&boundary)?;
        let (staged, compared) = self.compare(&mut next, pending, &target)?;
        let features = compared
            .deposit
            .present()
            .ok_or(HnnError::Unadmitted {
                reason: "observed precision requires the actual comparison's staged return",
            })?
            .linear()
            .iter()
            .filter(|step| step.locus == LinearLocus::Receiving(phases.ring()))
            .flat_map(|step| step.samples.iter().map(|sample| sample.feature.clone()))
            .collect::<Vec<Vec<Rat>>>();
        let deposited = self.deposit(&mut next, staged)?;
        let before_commit = next.constitution.commit();
        let before_exponent = next
            .constitution
            .lattice(Locus::ReceivingMap(phases.ring()))?
            .exponent();
        let balance_before = next.ledger.balance().clone();
        let event = if precision {
            next.constitution.receiving_precision_event(
                phases.ring(),
                &features,
                phases.tolerance(),
            )?
        } else {
            None
        };
        if let Some(event) = &event {
            // No handle or moment is cleared, and every refusal stays inside this cell's clone.
            next.publish_receiving_precision(event)?;
        }
        let mut source = Vec::new();
        let mut source_exponent_before = Vec::new();
        let mut source_exponent_after = Vec::new();
        let mut pair_read_after = Vec::new();
        if precision {
            for &ring in field.sources() {
                source_exponent_before.push((
                    ring,
                    next.constitution
                        .lattice(Locus::SourcePort(ring))?
                        .exponent(),
                ));
                let event = next.constitution.source_precision_event(
                    &field,
                    ring,
                    next.moment(&moment)
                        .expect("the continuing moment remains open"),
                )?;
                if let Some(event) = event {
                    next.publish_source_precision(&event)?;
                    source.push(event);
                }
                source_exponent_after.push((
                    ring,
                    next.constitution
                        .lattice(Locus::SourcePort(ring))?
                        .exponent(),
                ));
            }
            // All source events precede the readings and successor admission. For each offset
            // use the same contraction the event and SourceMoment::moment_parts consume.
            for &ring in field.sources() {
                let mut reads = Vec::new();
                for &offset in field.offsets() {
                    let port = next
                        .constitution
                        .pair_port(ring, offset)
                        .ok_or(HnnError::MissingSourcePort { ring })?;
                    if let Some(read) = next
                        .moment(&moment)
                        .expect("the continuing moment remains open")
                        .pair_read(&field, ring, offset, port)?
                    {
                        reads.push((offset, read));
                    }
                }
                pair_read_after.push((ring, reads));
            }
        }
        let precision = ObservedPrecisionReceipt {
            checked: precision,
            features,
            event,
            before_commit,
            after_commit: next.constitution.commit(),
            before_exponent,
            after_exponent: next
                .constitution
                .lattice(Locus::ReceivingMap(phases.ring()))?
                .exponent(),
            balance_before,
            balance_after: next.ledger.balance().clone(),
            source,
            source_exponent_before,
            source_exponent_after,
            pair_read_after,
        };
        // Same raw observation, NEW producing operands. Reencoding only the next cell is wrong.
        let successor = PairedObservation::admit(&field, &next.constitution, pairing)?;
        let ingestion = encode(&successor)?;
        let ingestion_commit = next.constitution.commit();
        let (_, ingested) = self.ingest(&mut next, Some(&moment), &ingestion)?;
        let consumed = ingested
            .forward
            .into_present()
            .expect("ingest returns its consumption");
        if consumed.cells != 1 {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation must consume exactly its compared cell",
            });
        }
        let (close, closed_balance) = if consumed.carry_out {
            let admitted = next.admitted.clone();
            let closed = self.close_aeon(&mut next, &admitted)?;
            let balance = closed
                .forward
                .present()
                .expect("close returns its boundary")
                .first_law
                .clone();
            (Some(closed.receipt), Some(balance))
        } else {
            (None, None)
        };
        let cells = next
            .moment(&moment)
            .expect("the continuing moment remains open")
            .cells();
        let receipt = ObservedCellReceipt {
            cells,
            comparison_commit,
            ingestion_commit,
            prediction: refined
                .forward
                .into_present()
                .expect("refine returns blind faces"),
            refine: refined.receipt,
            compare: compared.receipt,
            deposit: deposited.receipt,
            precision,
            ingest: ingested.receipt,
            close,
            closed_balance,
        };
        *resident = next;
        Ok(receipt)
    }
}

#[cfg(test)]
mod precision_tests {
    use super::*;
    use crate::hnn::paired::PairedCarrier;
    use crate::hnn::tests::learning::{OPEN_BUDGET, chain_declaration};
    use crate::ratio::integer;

    fn prepared(awaiting: bool) -> (Reference, Resident, PairingDeclaration, MomentId) {
        prepared_at(if awaiting { Some(1) } else { None })
    }

    fn prepared_at(
        steps_to_boundary: Option<u64>,
    ) -> (Reference, Resident, PairingDeclaration, MomentId) {
        let mut declaration = chain_declaration(1 << 16);
        declaration.receivers[0].ring = 0;
        declaration.receivers[0].aperture = 1;
        declaration.lattice.clear();
        let field = Field::declare(declaration.by_lattice_rule()).unwrap();
        let pairing = PairingDeclaration::Family {
            table: vec![(0, 1), (1, 0), (2, 3), (3, 2)],
        };
        let free = ExactRatMatrix::shaped(
            8,
            4,
            (0..8)
                .map(|r| {
                    (0..4)
                        .map(|c| integer(i64::from((r == 2 && c == 0) || (r == 3 && c == 2))))
                        .collect()
                })
                .collect(),
        )
        .unwrap();
        let source = PairedCarrier::complete_port(&field, 0, &pairing, &free).unwrap();
        let carrier = PairedCarrier::admit(&field, 0, &pairing, &source).unwrap();
        let material = crate::hnn::tests::learning::generic_within(&field, 81, OPEN_BUDGET)
            .with_ports(
                0,
                None,
                None,
                Some(ExactRatMatrix::zero(8, field.ring(0).width()).unwrap()),
            )
            .unwrap()
            .with_symmetric_source(0, source, carrier.symmetry())
            .unwrap();
        let current = if let Some(steps) = steps_to_boundary {
            Current::at(
                &field,
                field
                    .rings()
                    .iter()
                    .map(|ring| BigInt::from(ring.period() - steps))
                    .collect(),
            )
            .unwrap()
        } else {
            Current::at_rest(&field)
        };
        let port = Reference::new(4, OPEN_BUDGET);
        let mut resident = port.mount_with(&field, &current, material).unwrap();
        let cell = PairedObservation::admit(&field, resident.constitution(), &pairing)
            .unwrap()
            .encode(&[0])
            .unwrap();
        let (moment, _) = port.ingest(&mut resident, None, &cell).unwrap();
        assert_eq!(resident.awaiting_boundary(), steps_to_boundary == Some(1));
        // Unit fixture only: retain a legal sub-lattice imaginary component along an actual
        // blind receiving operand. No target or diagnostic output chooses its direction.
        let mut pilot = resident.clone();
        let phases = pilot.admitted[0].clone();
        let (pending, _) = port.refine(&mut pilot, &moment, &phases).unwrap();
        let features = pilot.receiving_inputs(&pending, &phases).unwrap().unwrap();
        let column = features[0]
            .iter()
            .position(|x| !x.is_zero())
            .expect("a reached receiving coordinate");
        let width = field.ring(0).width();
        let unit = resident
            .constitution
            .lattice(Locus::ReceivingMap(0))
            .unwrap()
            .unit();
        let mut text = resident.constitution.continuing_state(0).unwrap().to_text();
        let start = text.find(&format!("receiving 8 {width}\n")).unwrap();
        let at = start + text[start..].find("map-carry 0\n").unwrap();
        text.replace_range(
            at..at + "map-carry 0\n".len(),
            &format!("map-carry 1\n{} {}\n", width + column, unit / integer(4)),
        );
        let text = ContinuingState::stamped(&text, &resident.constitution).unwrap();
        let state = ContinuingState::from_text(&text).unwrap();
        resident.constitution = resident.constitution.clone().continued(&state).unwrap();
        (port, resident, pairing, moment)
    }

    fn manual_publication(
        port: &Reference,
        next: &mut Resident,
        pairing: &PairingDeclaration,
        moment: MomentId,
    ) -> (
        Vec<Vec<Rat>>,
        ReceivingPrecision,
        Constitution,
        crate::aeon::EnclosedBalance,
    ) {
        let phases = next.admitted[0].clone();
        let boundary = PairedObservation::admit(&next.field, &next.constitution, pairing).unwrap();
        let (pending, _) = port.refine(next, &moment, &phases).unwrap();
        let target = boundary.encode(&[2]).unwrap();
        let (staged, compared) = port.compare(next, pending, &target).unwrap();
        let features: Vec<Vec<Rat>> = compared
            .deposit
            .present()
            .unwrap()
            .linear()
            .iter()
            .filter(|step| step.locus == LinearLocus::Receiving(phases.ring()))
            .flat_map(|step| step.samples.iter().map(|sample| sample.feature.clone()))
            .collect();
        port.deposit(next, staged).unwrap();
        let before = next.constitution.clone();
        let ledger = next.ledger.balance().clone();
        let event = before.receiving_precision_event(phases.ring(), &features, phases.tolerance()).unwrap()
            .expect("the fixed unit fixture must actually publish a previously erased carried component");
        next.publish_receiving_precision(&event).unwrap();
        (features, event, before, ledger)
    }

    fn conserved(before: &Constitution, after: &Constitution, ring: usize) {
        let a = before.receiving_law(ring).unwrap();
        let b = after.receiving_law(ring).unwrap();
        for ((x, rx), (y, ry)) in a
            .map()
            .entries()
            .iter()
            .zip(a.map_remainder().entries())
            .zip(b.map().entries().iter().zip(b.map_remainder().entries()))
        {
            assert_eq!(x + rx, y + ry);
        }
        for ((x, rx), (y, ry)) in a
            .gram()
            .entries()
            .iter()
            .zip(a.gram_remainder().entries())
            .zip(b.gram().entries().iter().zip(b.gram_remainder().entries()))
        {
            assert_eq!(x + rx, y + ry);
        }
    }

    #[test]
    fn observed_precision_uses_actual_post_deposit_features_and_conserves_carried_law() {
        let (port, mut entry, pairing, moment) = prepared(false);
        let mut manual = entry.clone();
        let (features, event, before, ledger) =
            manual_publication(&port, &mut manual, &pairing, moment);
        let after_publication = manual.constitution.clone();
        let after_balance = manual.ledger.balance().clone();
        conserved(&before, &after_publication, event.ring());
        assert!(event.to_exponent() > event.from_exponent());
        assert_eq!(after_balance.publications, ledger.publications + 1);
        assert_eq!(after_balance.arrivals, ledger.arrivals);
        assert_eq!(after_balance.arrived, ledger.arrived);
        let arrived = manual.arrived.as_ref().unwrap();
        let mut charts = manual.charts.clone();
        assert_eq!(
            after_balance.closing.as_ref().unwrap(),
            &arrived
                .code_length(&manual.field, &manual.constitution, &mut charts)
                .unwrap()
                .0
        );
        let same_moment = manual.moments[&moment].clone();
        let held = format!("{manual:?}");
        assert!(manual.publish_receiving_precision(&event).is_err());
        assert_eq!(format!("{manual:?}"), held);
        let receipt = port
            .observe_cell_continuing_with_precision(&mut entry, &pairing, 2, None)
            .unwrap();
        assert_eq!(receipt.precision.features, features);
        assert_eq!(receipt.precision.event.as_ref(), Some(&event));
        assert_eq!(receipt.precision.before_commit, before.commit());
        assert_eq!(receipt.precision.after_commit, after_publication.commit());
        assert_eq!(receipt.precision.balance_before, ledger);
        assert_eq!(receipt.precision.balance_after, after_balance);
        assert_eq!(receipt.ingestion_commit, after_publication.commit());
        assert_eq!(entry.continuing().unwrap().0, moment);
        assert_eq!(entry.moments[&moment].cells(), same_moment.cells() + 1);
        assert_eq!(
            entry.arrived.as_ref().unwrap().producing_receiver,
            entry.arrived.as_ref().unwrap().ratio.phases().clone()
        );
    }

    #[test]
    fn observed_precision_late_ingest_refusal_rolls_back_a_successful_candidate_publication() {
        let (port, mut entry, pairing, moment) = prepared(true);
        let mut manual = entry.clone();
        let (_, event, before, _) = manual_publication(&port, &mut manual, &pairing, moment);
        assert!(manual.constitution.commit() > before.commit());
        assert!(event.to_exponent() > event.from_exponent());
        let ingestion = PairedObservation::admit(&manual.field, &manual.constitution, &pairing)
            .unwrap()
            .encode(&[2])
            .unwrap();
        assert!(matches!(
            port.ingest(&mut manual, Some(&moment), &ingestion),
            Err(HnnError::AeonAwaitingClose)
        ));
        let unchanged = format!("{entry:?}");
        assert!(matches!(
            port.observe_cell_continuing_with_precision(&mut entry, &pairing, 2, None),
            Err(HnnError::AeonAwaitingClose)
        ));
        assert_eq!(format!("{entry:?}"), unchanged);
    }

    #[test]
    fn observed_source_publication_late_ingest_refusal_rolls_back_the_whole_cell() {
        let (port, mut entry, pairing, moment) = prepared_at(Some(2));
        let field = entry.field.clone();
        let width = field.ring(0).width();
        // Keep the paired normal law and actual moment. A separate fixed carried-state control
        // puts all pair outputs at zero and retains one legal sub-lattice output coordinate.
        let pair = crate::hnn::moment::PairPort::new(
            vec![vec![Rat::zero(); width]; width],
            vec![vec![Rat::one(); field.alphabet()]; width],
            vec![vec![Rat::one(); field.alphabet()]; width],
        )
        .unwrap();
        entry.constitution = entry.constitution.clone().with_pair(0, 1, pair).unwrap();
        let unit = entry
            .constitution
            .lattice(Locus::SourcePort(0))
            .unwrap()
            .unit();
        let text = entry.constitution.continuing_state(0).unwrap().to_text();
        assert!(text.contains("carries 0\n"));
        let text = text.replacen(
            "carries 0\n",
            &format!("carries 1\nsource 0 pair 1 0 1\n0 {}\n", unit / integer(4)),
            1,
        );
        let text = text.replacen("clocks 0\n", "clocks 1\nsource 0 4\n", 1);
        let text = ContinuingState::stamped(&text, &entry.constitution).unwrap();
        let state = ContinuingState::from_text(&text).unwrap();
        entry.constitution = entry.constitution.clone().continued(&state).unwrap();
        let placement =
            OccurrencePlacement::at(&field, &entry.current, &[vec![0; field.rings().len()]])
                .unwrap();
        let cell = PairedObservation::admit(&field, &entry.constitution, &pairing)
            .unwrap()
            .encode_placed(&[0], &placement)
            .unwrap();
        port.ingest(&mut entry, Some(&moment), &cell).unwrap();
        assert!(entry.awaiting_boundary());
        assert_eq!(entry.moment(&moment).unwrap().cells(), 2);

        // Show that the same candidate really publishes a source event before its late refusal.
        let mut candidate = entry.clone();
        let phases = candidate.admitted[0].clone();
        let boundary = PairedObservation::admit(&field, &candidate.constitution, &pairing).unwrap();
        let (pending, _) = port.refine(&mut candidate, &moment, &phases).unwrap();
        let (staged, compared) = port
            .compare(&mut candidate, pending, &boundary.encode(&[2]).unwrap())
            .unwrap();
        let features: Vec<Vec<Rat>> = compared
            .deposit
            .present()
            .unwrap()
            .linear()
            .iter()
            .filter(|step| step.locus == LinearLocus::Receiving(phases.ring()))
            .flat_map(|step| step.samples.iter().map(|sample| sample.feature.clone()))
            .collect();
        port.deposit(&mut candidate, staged).unwrap();
        if let Some(event) = candidate
            .constitution
            .receiving_precision_event(phases.ring(), &features, phases.tolerance())
            .unwrap()
        {
            candidate.publish_receiving_precision(&event).unwrap();
        }
        let source = candidate
            .constitution
            .source_precision_event(&field, 0, candidate.moment(&moment).unwrap())
            .unwrap()
            .expect("the late-refusal candidate must actually have a source event");
        let before_publication = candidate.constitution.commit();
        candidate.publish_source_precision(&source).unwrap();
        assert_eq!(candidate.constitution.commit(), before_publication + 1);
        let ingestion = PairedObservation::admit(&field, &candidate.constitution, &pairing)
            .unwrap()
            .encode(&[2])
            .unwrap();
        assert!(matches!(
            port.ingest(&mut candidate, Some(&moment), &ingestion),
            Err(HnnError::AeonAwaitingClose)
        ));
        let before = format!("{entry:?}");
        assert!(matches!(
            port.observe_cell_continuing_with_precision(&mut entry, &pairing, 2, None,),
            Err(HnnError::AeonAwaitingClose)
        ));
        assert_eq!(format!("{entry:?}"), before);
    }

    #[test]
    fn observed_precision_actual_publication_closes_and_restores_its_reached_endpoint() {
        let (port, mut entry, pairing, moment) = prepared_at(Some(2));
        let opening = entry.constitution.clone();
        // Explicitly place this same observed class at the next joint zero phase.
        // Class-selected lock fits alone need not tick every ring for class 2.
        let placement = OccurrencePlacement::at(
            &entry.field,
            &entry.current,
            &[vec![0; entry.field.rings().len()]],
        )
        .unwrap();
        let receipt = port
            .observe_cell_continuing_with_precision(&mut entry, &pairing, 2, Some(&placement))
            .unwrap();
        assert!(
            receipt.precision.event.is_some(),
            "actual publication at the cell crossing close"
        );
        assert!(receipt.close.is_some());
        let before_close = &receipt.precision.balance_after;
        assert_eq!(
            before_close.publications,
            receipt.precision.balance_before.publications + 1
        );
        let closed = receipt.closed_balance.as_ref().unwrap();
        assert_eq!(closed.publications, before_close.publications);
        assert_eq!(closed.published, before_close.published);
        assert_eq!(entry.ledger.balance().publications, 0);
        assert_eq!(entry.ledger.balance().closing, closed.closing);
        assert_eq!(entry.ledger.balance().opening, closed.closing);
        assert_eq!(entry.continuing().unwrap().0, moment);
        let state = entry.continuing_state(0).unwrap();
        let state = ContinuingState::from_text(&state.to_text()).unwrap();
        assert!(state.passage().unwrap().starts_with("resident-passage 4\n"));
        let mut cold = port
            .mount_continued(
                &entry.field,
                &Current::at_rest(&entry.field),
                opening,
                &state,
            )
            .unwrap();
        assert_eq!(cold.ledger.balance(), entry.ledger.balance());
        let warm_next = port
            .observe_cell_continuing_with_precision(&mut entry, &pairing, 0, None)
            .unwrap();
        let cold_next = port
            .observe_cell_continuing_with_precision(&mut cold, &pairing, 0, None)
            .unwrap();
        assert_eq!(warm_next, cold_next);
        assert_eq!(
            entry.continuing_state(0).unwrap(),
            cold.continuing_state(0).unwrap()
        );
    }
}
