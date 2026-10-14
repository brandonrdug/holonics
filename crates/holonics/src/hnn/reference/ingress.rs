//! Native source ingress is independent of prediction, comparison and deposition.
//!
//! [definition; agent-inferred, October 12] Stage the actual consumed prefix through the
//! existing moment/capacity/clock/address laws. The physical opener and its differential
//! admit this candidate before its source handle, frame and address are published. A refused
//! opening therefore changes neither the handle counter nor any source owner. This is one
//! present moment; it retains no passage history and reissues no resident identity.

use super::*;

#[derive(Clone, Debug)]
pub(super) enum RecordedSourceBinding {
    EnteredId { moment: MomentId, current: Current, },
    PresentArc { moment: Arc<SourceMoment>, current: Current, },
}

impl RecordedSourceBinding {
    pub(super) fn current(&self) -> &Current {
        match self { Self::EnteredId { current, .. } | Self::PresentArc { current, .. } => current, }
    }
    pub(super) fn bits(&self) -> u64 {
        let frame: u64 = self.current().lift().iter().map(|x| x.bits() + 1).sum();
        frame + match self { Self::PresentArc { moment, .. } => moment.dense_bits(),
            Self::EnteredId { .. } => 0, }
    }
}

/// Detached source owners awaiting the actual zero-tick native opening.
#[derive(Debug)]
pub(crate) struct PreparedSourceIngress {
    found: Current,
    found_count: u64,
    current: Current,
    moments: BTreeMap<MomentId, SourceMoment>,
    address: ActiveAddress,
    aeon: AeonState,
    id: MomentId,
    new_handle: bool,
    ingested: IngestReturn,
    elapsed: Duration,
}

impl PreparedSourceIngress {
    pub(crate) fn current(&self) -> &Current { &self.current }
    pub(crate) fn moment(&self) -> &SourceMoment {
        self.moments.get(&self.id).expect("the staged source moment")
    }
    pub(crate) fn id(&self) -> MomentId { self.id }
    pub(crate) fn ingested(&self) -> &IngestReturn { &self.ingested }
}

impl Resident {
    /// The same source admission as the execution port, with all writes detached until the
    /// native physical source opening, recording and column transport have been admitted.
    pub(crate) fn prepare_recorded_source_ingress(
        &self, moment: Option<&MomentId>, cells: &Encoded,
    ) -> Result<PreparedSourceIngress, HnnError> {
        self.admit_recorded_ingress_current()?;
        self.admit_exact_current_point()?;
        if !self.pending.is_empty() || !self.staged.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "native source ingress has no outstanding comparison or staged publication",
            });
        }
        let recording = self.recording.as_ref().ok_or(HnnError::Unadmitted {
            reason: "recorded source ingress preserves an actually bound recording",
        })?;
        let recorded = recording.ring();
        self.field.admit(cells)?;
        if cells.sources().iter().any(|&(g, _)| g == recorded) {
            return Err(HnnError::Unadmitted {
                reason: "native source ingress does not impose on the immutable recorded ring",
            });
        }
        self.prepare_source_ingress_on(moment, cells, Some(recorded))
    }

    /// The common detached actual-prefix owner. `recorded` adds the existing
    /// held recording's stationary source-clock condition; no second intake
    /// law is introduced by the boundary-memory consumer.
    pub(super) fn prepare_source_ingress_on(
        &self, moment: Option<&MomentId>, cells: &Encoded, recorded: Option<usize>,
    ) -> Result<PreparedSourceIngress, HnnError> {
        self.field.admit(cells)?;
        if !cells.is_translation() {
            return Err(HnnError::Unadmitted {
                reason: "the native address admits external translation occurrences",
            });
        }
        if self.aeon.awaiting { return Err(HnnError::AeonAwaitingClose); }
        if let Some(id) = moment { self.issuer.admit(id)?; }
        if !cells.is_empty() { self.field.capacity_for(cells)?; }
        for open in self.moments.values() {
            SourceCapacity::checked_of(open, &self.field, &self.current)?;
        }

        let start = Instant::now();
        let mut current = self.current.clone();
        let mut moments = self.moments.clone();
        let mut address = self.address.clone();
        let mut aeon = self.aeon.clone();
        let (id, new_handle) = match moment {
            Some(id) if moments.contains_key(id) => (*id, false),
            Some(id) => { return Err(HnnError::UnknownHandle { handle: Handle::Moment(*id), });
            }
            None => {
                // Preview only: Issuer::publish is the final transaction's first infallible
                // write after this exact preview has been checked again.
                let id = self.next_handle()?;
                let incidence: Vec<_> = cells.sources().iter().map(|&(g, _)| g).collect();
                let open = SourceMoment::open_with_on(&self.field, &current,
                    &self.constitution, &incidence,)?;
                moments.insert(id, open);
                (id, true)
            }
        };
        let before = current.lift().to_vec();
        let open = moments.get_mut(&id).expect("the admitted source moment");
        let forward = open.ingest(&self.field, &mut current, cells)?;
        let capacity = SourceCapacity::checked_of(open, &self.field, &current)?;
        let n = open.cells();
        let moment_bits = open.dense_bits();
        let ticks: Vec<_> = current.lift().iter().zip(&before)
            .map(|(after, before)| { u64::try_from(after - before)
                .map_err(|_| HnnError::CountOverflow)
            })
            .collect::<Result<_, _>>()?;
        if recorded.is_some_and(|ring| current.lift()[ring] != before[ring]) {
            return Err(HnnError::Unadmitted {
                reason: "native source ingress leaves the recorded navigator lift unchanged",
            });
        }
        for (other_id, other) in &moments {
            if *other_id != id && forward.cells != 0 {
                other.check_clock_synchronization(&self.field, &current,
                    forward.cells as u64, &ticks,)?;
            }
        }
        for (at, code) in cells.classes_read().take(forward.cells).enumerate() {
            address.receive_at(code, cells.advance(at))?;
        }
        let opening = if forward.carry_out { current.lift() } else { &aeon.opening };
        if !address.reader().agrees(&self.field, &current, opening) {
            return Err(HnnError::Shape {
                what: "the native source address and actually reached lift",
                expected: self.field.rings().len(), found: 0,
            });
        }
        address.refresh(&self.field, &self.constitution)?;
        if forward.cells != 0 {
            aeon.keys_admitted = false;
            for (other_id, other) in &mut moments {
                if *other_id != id {
                    other.synchronize_clock(&self.field, &current,
                        forward.cells as u64, &ticks)?;
                }
            }
        }
        aeon.cells = aeon.cells.checked_add(forward.cells as u64)
            .ok_or(HnnError::CountOverflow)?;
        aeon.contiguous = aeon.contiguous.checked_add(forward.cells as u64)
            .ok_or(HnnError::CountOverflow)?;
        if forward.carry_out { aeon.awaiting = true; }
        let detail = ReceiptDetail::Ingest {
            cells: forward.cells as u64, moment_bits, capacity,
            source_bits: n * ceil_log2(&BigUint::from(self.field.alphabet())),
            carry_out: forward.carry_out,
        };
        let mut work = ExactWork::nothing();
        work.resident(moment_bits);
        for _ in 0..forward.cells { work.stepped(); }
        let order = source_order(&self.field, current.lift(), n);
        let ingested = IngestReturn {
            forward, order,
            receipt: receipt(&self.field, &ticks, &Rat::one(), work, detail)?,
        };
        Ok(PreparedSourceIngress {
            found: self.current.clone(), found_count: self.issuer.count(), current,
            moments, address, aeon, id, new_handle, ingested, elapsed: start.elapsed(),
        })
    }

    /// Final source publication preflight. The detached candidate cannot consume a different
    /// resident's handle preview or be applied after its frame/count has changed.
    pub(crate) fn admit_source_ingress_publication(
        &self, stage: &PreparedSourceIngress,
    ) -> Result<(), HnnError> {
        if stage.found != self.current || stage.found_count != self.issuer.count()
            || stage.id.resident() != self.issuer.occurrence()
            || (stage.new_handle && stage.id != self.next_handle::<MomentId>()?)
            || (!stage.new_handle && !self.moments.contains_key(&stage.id))
        {
            return Err(HnnError::Unadmitted {
                reason: "source ingress publishes only its unchanged native occurrence and handle preview",
            });
        }
        Ok(())
    }

    /// Called only after every physical/source preflight. The exact exclusive preview is
    /// rechecked above, so publishing its handle and replacing detached owners cannot fail.
    pub(crate) fn commit_source_ingress(&mut self, stage: PreparedSourceIngress) {
        self.commit_source_ingress_on(stage, true);
    }

    pub(super) fn commit_source_ingress_on(&mut self, stage: PreparedSourceIngress, recorded: bool) {
        if stage.new_handle {
            self.issuer.publish(&stage.id).expect("the exclusively admitted source preview");
        }
        if recorded {
            self.recorded_source = Some(RecordedSourceBinding::EnteredId {
                moment: stage.id, current: stage.current.clone(),
            });
        }
        self.current = stage.current;
        self.moments = stage.moments;
        self.address = stage.address;
        self.aeon = stage.aeon;
        self.wall.ingest += stage.elapsed;
    }

    pub(crate) fn bound_recorded_source(&self) -> Result<&SourceMoment, HnnError> {
        let Some(RecordedSourceBinding::EnteredId { moment, current }) = self.recorded_source.as_ref() else {
            return Err(HnnError::Unadmitted {
            reason: "recorded source continuation follows an actually published native ingress",
            });
        };
        if current != &self.current {
            return Err(HnnError::Unadmitted {
                reason: "recorded source continuation preserves its admitted source frame",
            });
        }
        self.moments.get(moment).ok_or(HnnError::UnknownHandle {
            handle: Handle::Moment(*moment),
        })
    }

    pub(crate) fn has_bound_recorded_source(&self) -> bool {
        matches!(self.recorded_source, Some(RecordedSourceBinding::EnteredId { .. }))
    }

    pub(crate) fn recorded_continuation_source(&self) -> Result<&SourceMoment, HnnError> {
        match self.recorded_source.as_ref() {
            Some(RecordedSourceBinding::EnteredId { .. }) => self.bound_recorded_source(),
            Some(RecordedSourceBinding::PresentArc { moment, current }) if current == &self.current =>
            { Ok(moment)
            }
            _ => Err(HnnError::Unadmitted {
                reason: "recorded continuation consumes its actual present native source and frame",
            }),
        }
    }

    pub(crate) fn recorded_continuation_source_arc(&self) -> Result<Arc<SourceMoment>, HnnError> {
        self.recorded_continuation_source()?;
        match self.recorded_source.as_ref().expect("admitted") {
            RecordedSourceBinding::PresentArc { moment, .. } => Ok(moment.clone()),
            RecordedSourceBinding::EnteredId { .. } => {
                Ok(Arc::new(self.bound_recorded_source()?.clone()))
            }
        }
    }

    pub(super) fn prepare_recorded_source_publication(&self,
        source: crate::hnn::word::continuation::RecordedSourceOperand,
        material: &Constitution, recording: &crate::hnn::word::RecordingCarry,
        point: &ReceptionCarry,
    ) -> Result<RecordedSourceBinding, HnnError> {
        source.admit(&self.field, material, &self.current, recording, point)?;
        if let Some(binding @ RecordedSourceBinding::EnteredId { .. }) = &self.recorded_source {
            if binding.current() != source.current()
                || self.bound_recorded_source()? != source.source().as_ref() {
                return Err(HnnError::Unadmitted {
                    reason: "a recorded publication retains its actual entered source future",
                });
            }
            return Ok(binding.clone());
        }
        let (moment, current) = source.into_present();
        Ok(RecordedSourceBinding::PresentArc { moment, current })
    }

    /// Publish a zero-full-tick source entrance and its prospective columns. Ordinary reception
    /// still requires one new Word; this distinct owner requires identical recording/J counts.
    /// The producer supplies the canonical post-projection/injection carry, whose lattice
    /// representative and new remainder were checked by the actual native opening owner.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn publish_recorded_source_ingress(
        &mut self, stage: PreparedSourceIngress, canonical: ReceptionCarry,
        recording: crate::hnn::word::RecordingCarry, charts: Charts,
        prepared: crate::hnn::propagation::PreparedOperands,
        variation: Option<crate::hnn::word::variation::HeldContactVariation>, chart: &Encoded,
    ) -> Result<(), HnnError> {
        self.publish_recorded_source_ingress_on(
            stage, canonical, recording, charts, prepared, variation, chart, None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn publish_recorded_source_ingress_on(
        &mut self,
        stage: PreparedSourceIngress,
        canonical: ReceptionCarry,
        recording: crate::hnn::word::RecordingCarry,
        charts: Charts,
        prepared: crate::hnn::propagation::PreparedOperands,
        variation: Option<crate::hnn::word::variation::HeldContactVariation>,
        chart: &Encoded,
        boundary: Option<crate::hnn::word::SourceBoundaryCarry>,
    ) -> Result<(), HnnError> {
        self.admit_recorded_ingress_current()?;
        match (&self.participating_world, &boundary) {
            (None, None) => {}
            (Some(world), Some(next)) => world.admit_boundary_candidate(next)?,
            _ => {
                return Err(HnnError::Unadmitted {
                    reason: "source ingress transports or projects the actual World boundary fibre atomically",
                });
            }
        }
        self.admit_exact_current_point()?;
        self.admit_receiving_chart(chart)?;
        self.admit_source_ingress_publication(&stage)?;
        let before = self.carried.as_ref().ok_or(HnnError::Unadmitted {
            reason: "native ingress joins the actually carried physical point",
        })?;
        let response_matches = match (self.held_contact_variation.as_ref(), variation.as_ref()) {
            (None, None) => true,
            (Some(old), Some(next)) => { next.matches(&self.constitution, &canonical)
                && next.coordinates() == old.coordinates()
                && next.action() == old.action()
                && next.linearization() == old.linearization()
                && next.reading().words == old.reading().words
                && next.reading().next_tick == old.reading().next_tick
                && next.reading().column_ticks == old.reading().column_ticks
            }
            _ => false,
        };
        if self.recording.as_ref() != Some(&recording)
            || canonical.ticks != before.ticks || recording.ticks() != canonical.ticks
            || !canonical.fits(&self.field)
            || !response_matches
            || canonical.conductances != before.conductances
            || canonical.momenta != before.momenta
            || canonical.resonator_momenta != before.resonator_momenta
        {
            return Err(HnnError::Unadmitted {
                reason: "zero-tick source publication preserves recording, canonical references/momenta and the transported response's parameter/clock/work domain",
            });
        }
        let ring = recording.ring();
        if canonical.change.resonators.get(ring).and_then(Option::as_ref)
            .is_none_or(|[q, w]| q != recording.state()[0] || w != recording.state()[1])
        {
            return Err(HnnError::Unadmitted {
                reason: "native source ingress preserves the recording's actual state",
            });
        }
        for (a, state) in canonical.change.states.iter().enumerate() {
            let factor = crate::hnn::field::FieldMaterial::contact_storage(&self.constitution, a);
            let capacity = factor.multiply(&factor.transpose()?)?;
            if capacity.apply(&state[1])? != canonical.momenta[a] {
                return Err(HnnError::HeldMomentum { contact: a });
            }
            let exponent = contact_exponent(&self.field, a, stage.current.lift())?;
            if exponent.phase != 0 || power_of_two(&exponent.carry)?
                * self.field.contact(a).admittance() != canonical.conductances[a]
            {
                return Err(HnnError::ContinuingState {
                    what: "the zero-tick ingress's actual native port frame",
                });
            }
        }
        for (g, (state, momentum)) in canonical.change.resonators.iter()
            .zip(&canonical.resonator_momenta).enumerate()
        {
            if let (Some([_, rate]), Some(momentum)) = (state, momentum) {
                let resonator = self.constitution.resonator(g).ok_or(HnnError::Resonator {
                    ring: g, what: "an ingress carries its declared loaded material",
                })?;
                if resonator.forms().0.apply(rate)? != *momentum {
                    return Err(HnnError::Resonator {
                        ring: g, what: "an ingress preserves canonical loaded momentum",
                    });
                }
            }
        }
        // All remaining writes are infallible and are one native publication. Neither a
        // source handle nor its frame is visible if any physical check above refused.
        self.commit_source_ingress(stage);
        if let Some(boundary) = boundary {
            self.participating_world
                .as_mut()
                .expect("admitted World")
                .acknowledge(boundary);
        }
        self.carried = Some(canonical);
        self.recording = Some(recording);
        self.held_contact_variation = variation;
        self.receiving_chart = Some(chart.clone());
        self.charts = charts;
        self.prepared_recorded = prepared;
        Ok(())
    }
}
