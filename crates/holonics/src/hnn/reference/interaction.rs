//! One retained current for execution and its exact/charted receiving views (Refs #73 #62).
//!
//! The source navigator lift and the absolute carried crossing are distinct clocks. A section
//! receiver declares its station entrance at the live lift; it does not advance that lift. The
//! existing execution port alone advances it through an ingested Encoded passage.

use super::*;

mod publication;
mod cohort;

use crate::hnn::field::FieldMaterial;
use crate::holon::HolonState;

fn coefficients(change: &EndChange) -> impl Iterator<Item = &Rat> {
    change.storage.iter().chain(change.arrivals.iter().flatten())
        .chain(change.states.iter().flatten())
        .chain(change.resonators.iter().flatten().flatten()).flatten()
}

/// Explicitly discarded receiving future. The physical constitution, joined current
/// and immutable recording continue. Subsequent comparisons have a newly declared
/// prospective origin; none returns through the discarded differential.
#[derive(Clone, Debug)]
pub struct ForgottenReceivingResponse {
    pub chart: Option<Encoded>,
    pub variation: Option<crate::hnn::word::variation::VariationReading>,
    pub action: Option<crate::hnn::word::variation::ContactVariationAction>,
    pub linearization: Option<crate::hnn::word::variation::ContactLinearization>,
    /// The native imposed-source continuation that is ended at the same boundary.
    /// The source moment itself remains in the ordinary passage owners.
    pub source: Option<ForgottenRecordedSource>,
}

#[derive(Clone, Debug)]
pub enum ForgottenRecordedSource {
    Entered { moment: MomentId, current: Current, },
    Present { moment: Arc<SourceMoment>, current: Current, },
}

impl Resident {
    /// The actual coupled current's enclosure, at the same crossing as `carried()`.
    /// None supplies no counterfactual accuracy claim. It never substitutes a work residual.
    pub fn carry_error(&self) -> Option<&EndChange> {
        self.carried_error.as_ref()
    }

    /// A receiving view opens the shared current with no absorption. Its constructor admits
    /// this future; the absolute crossing index already distinguishes complete and partial words.
    pub fn reception_opening(&self) -> WordOpening {
        if let Some(memory) = &self.folded {
            // A boundary current is never advertised as rest. Operations that
            // change its admitted future first use explicit atomic reopening;
            // this value-only view decodes the contemporary point.
            let (carry, _) = memory.carry(self).expect("an issued boundary current has its checked native decoder");
            return WordOpening::Received { carry, absorption: Absorption::Nothing };
        }
        match &self.carried {
            Some(carry) => WordOpening::Received {
                carry: carry.clone(), absorption: Absorption::Nothing,
            },
            None => WordOpening::Rest,
        }
    }

    pub(crate) fn admit_exact_current(&self) -> Result<(), HnnError> {
        self.admit_no_participating_world()?;
        self.admit_recorded_current()
    }

    /// The exact current admission of the recorded refine: every guard of [`Self::admit_exact_current`]
    /// but the recording's own.
    pub(crate) fn admit_recorded_current(&self) -> Result<(), HnnError> {
        if self.participating_world.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "this view has no participating World transport, derivative or passage serialization",
            });
        }
        if self.held_contact_variation.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "this consumer has no transport or rebase for the held contact material variation",
            });
        }
        if self.recorded_source.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "this consumer has no transport for the bound native source continuation",
            });
        }
        self.admit_exact_current_point()
    }

    /// Admission for the native complete-tick recorded contact passage. This consumer
    /// transports the recording and the prospective contact columns together. The
    /// phased recorded reader keeps its narrower admission above.
    pub(crate) fn admit_recorded_contact_current(&self) -> Result<(), HnnError> {
        if self.participating_world.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "the recorded contact passage has no participating World transport",
            });
        }
        self.admit_recorded_point()
    }

    fn admit_recorded_point(&self) -> Result<(), HnnError> {
        self.admit_exact_current_point()?;
        if let Some(held) = &self.held_contact_variation {
            let carry = self.carried.as_ref().ok_or(HnnError::Unadmitted {
                reason: "recorded contact columns continue on their actual carried point",
            })?;
            if !held.matches(&self.constitution, carry) {
                return Err(HnnError::Unadmitted {
                    reason: "recorded contact columns keep their producing material and clock",
                });
            }
        }
        if let Some(recording) = &self.recording {
            if self.carried.as_ref().is_none_or(|carry| carry.ticks != recording.ticks()) {
                return Err(HnnError::Unadmitted {
                    reason: "the recorded contact passage keeps both currents at one crossing",
                });
            }
        }
        Ok(())
    }

    /// Separate from the contact-only passage: the real World and recording share every hop.
    pub(crate) fn admit_recorded_world_current(&self) -> Result<(), HnnError> {
        self.admit_recorded_world_current_kind(false)
    }

    pub(crate) fn admit_recorded_coupled_world_current(&self) -> Result<(), HnnError> {
        self.admit_recorded_world_current_kind(true)
    }

    fn admit_recorded_world_current_kind(&self,coupled:bool) -> Result<(), HnnError> {
        self.admit_recorded_point()?;
        let world = self
            .participating_world
            .as_ref()
            .ok_or(HnnError::Unadmitted {
                reason: "an actual recorded participating World",
            })?;
        let boundary = world.source_boundary().ok_or(HnnError::Unadmitted {
            reason: "the recorded World's actual source-wave codec",
        })?;
        let recording = self.recording.as_ref().ok_or(HnnError::Unadmitted {
            reason: "the actual independent pressure recording",
        })?;
        let carry = self.carried.as_ref().ok_or(HnnError::Unadmitted {
            reason: "the recorded World's actual native point",
        })?;
        match (&self.held_contact_variation,coupled) {
            (None,false)=>{},
            (Some(held),true)=>held.admit_coupled_world(world)?,
            _=>return Err(HnnError::Unadmitted {
                reason:"receiving-only and explicitly coupled World scopes are distinct admitted futures",
            }),
        }
        if !self.pending.is_empty()
            || !self.staged.is_empty()
            || self.opens != Opens::OnMotion
            || !world.is_available()
            || world.native_tick()? != carry.ticks
            || boundary.tick() != carry.ticks
            || boundary.ring() == recording.ring()
            || self
                .world_model
                .as_ref()
                .is_some_and(|model| model.tick() != world.state().commit)
        {
            return Err(HnnError::Unadmitted {
                reason: "the recorded World keeps one acknowledged current without an unsupported contact derivative or pending return",
            });
        }
        self.recorded_continuation_source()?;
        Ok(())
    }

    pub(crate) fn admit_recorded_ingress_current(&self) -> Result<(), HnnError> {
        if self.participating_world.is_some() {
            self.admit_recorded_world_current()
        } else {
            self.admit_recorded_contact_current()
        }
    }

    pub(crate) fn bind_recorded_participating_world(
        &mut self,
        mut world: crate::hnn::physical::action::BoundJointWorld,
        ring: usize,
    ) -> Result<(), HnnError> {
        self.admit_recorded_contact_current()?;
        self.admit_receiving_chart(world.common_chart())?;
        if self.held_contact_variation.is_some()
            || !self.pending.is_empty()
            || !self.staged.is_empty()
            || self.opens != Opens::OnMotion
        {
            return Err(HnnError::Unadmitted {
                reason: "binding a recorded World preserves the source and point and requires an explicitly ended differential",
            });
        }
        let carry = self.carried.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a recorded World binds the existing carried point",
        })?;
        let recording = self.recording.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a recorded World binds beside the existing pressure port",
        })?;
        if ring == recording.ring() {
            return Err(HnnError::Unadmitted {
                reason: "the World and pressure recording use distinct actual source ports",
            });
        }
        let mut charts = self.charts.clone();
        let mut prepared = self.prepared_recorded.clone();
        let (word, _) = Word::continue_source_received_recorded_prepared(
            &self.field,
            &self.constitution,
            &self.current,
            self.recorded_continuation_source_arc()?,
            &mut charts,
            carry,
            recording,
            &mut prepared,
        )?;
        world.bind_recorded_port(&word, ring)?;
        self.participating_world = Some(world);
        Ok(())
    }

    pub(crate) fn admit_no_participating_world(&self) -> Result<(), HnnError> {
        if self.participating_world.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "this view has no participating World transport, derivative or passage serialization",
            });
        }
        if self.recording.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "this consumer has no transport for the recording's continuing point (the recorded refine continues it)",
            });
        }
        Ok(())
    }

    /// The recording's continuing point, where a recorded refine wrote one
    /// ([`Reference::refine_recorded`]).
    pub fn recording(&self) -> Option<&crate::hnn::word::RecordingCarry> {
        self.recording.as_ref()
    }

    pub fn participating_world(&self) -> Option<&crate::hnn::physical::action::BoundJointWorld> {
        self.participating_world.as_ref()
    }

    /// The World's learned model, where one is bound (`physical::action::model`).
    pub fn world_model(&self) -> Option<&crate::hnn::physical::action::WorldModel> {
        self.world_model.as_ref()
    }

    /// **Bind the World's learned model** beside the bound World: refused without a World, with a
    /// model already bound, when the model's founded tick is not the World's actual tick, or when a
    /// key is off the source's declared frame: the bound source ring's realified width (the wave the
    /// World admits on its external ports), its admittance on every port, and the field's step
    /// (`physical::action::model`, Admission).
    pub(crate) fn bind_world_model(&mut self,
        model: crate::hnn::physical::action::WorldModel,) -> Result<(), HnnError>
    {
        let world = self.participating_world.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a World model is bound beside an actual retained participating World",
        })?;
        let source = if let Some(boundary) = world.source_boundary() {
            boundary.ring()
        } else {
            let [source] = self.field.sources() else {
            return Err(HnnError::Unadmitted {
                reason: "a World model reads one actual bound source ring's wave frame",
            });
            };
            *source
        };
        let ring = self.field.ring(source);
        if self.world_model.is_some() || model.tick() != world.state().commit {
            return Err(HnnError::Unadmitted {
                reason: "one World model, founded at the bound World's actual tick",
            });
        }
        if model.keys().iter().any(|key| {
            key.ports() != ring.width()
                || key.admittance().iter().any(|y| y != ring.admittance())
                || key.step() != self.field.step()
        }) {
            return Err(HnnError::Unadmitted {
                reason: "every World model key on the source ring's wave width, admittance and step; no transport between frames is declared",
            });
        }
        self.world_model = Some(model);
        Ok(())
    }

    /// **Absorb an encounter's actually executed steps** into the World model, completed or
    /// interrupted. It cannot fail: a key's own failure holds that key, and the memory's tick
    /// advances with every step.
    pub(crate) fn absorb_world_encounter(
        &mut self,
        encounter: &crate::hnn::physical::action::NativeEncounter,
    ) {
        if let Some(model) = self.world_model.as_mut() {
            for step in encounter.steps() {
                model.absorb(step, &encounter.observations_at(step.native_tick));
            }
        }
    }

    pub(crate) fn participating_world_mut(&mut self,)
        -> Result<&mut crate::hnn::physical::action::BoundJointWorld, HnnError>
    {
        self.participating_world.as_mut().ok_or(HnnError::Unadmitted {
            reason: "an actual retained participating World precedes native action execution",
        })
    }

    pub(crate) fn bind_participating_world(&mut self,
        world: crate::hnn::physical::action::BoundJointWorld,) -> Result<(), HnnError>
    {
        self.admit_exact_current()?;
        self.admit_receiving_chart(world.common_chart())?;
        if !self.pending.is_empty() || !self.staged.is_empty()
            || self.opens != Opens::OnMotion || self.field.sources().len() != 1
        {
            return Err(HnnError::Unadmitted {
                reason: "one retained World on a continuing source current without pending returns",
            });
        }
        let source = self.field.sources()[0];
        let wave = vec![Rat::zero(); self.field.ring(source).width()];
        world.admit(world.common_chart(), &wave, self.field.ring(source).admittance(),
            self.field.step(), self.carried.as_ref().map_or(0, |c| c.ticks),)?;
        let ops = crate::hnn::propagation::Operands::exact_at_cut(&self.field,
            &self.constitution, &self.current,)?;
        if ops.resonators()[source].is_some() {
            return Err(HnnError::Unadmitted {
                reason: "the actual World return requires a nonloaded source storage port",
            });
        }
        self.participating_world = Some(world);
        Ok(())
    }

    pub(crate) fn admit_exact_current_point(&self) -> Result<(), HnnError> {
        if self.folded.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "this future reopens the contemporary native boundary memory before reading or changing its current",
            });
        }
        if self.carried_error.as_ref().is_some_and(|e| coefficients(e).any(|x| !x.is_zero())) {
            return Err(HnnError::Unadmitted {
                reason: "this current carries an enclosure whose transport this consumer does not admit",
            });
        }
        Ok(())
    }

    /// Admit a prospective fixed-material differential on the existing current.
    /// No physical coordinate is reset; the derivative before this declaration is not claimed.
    pub fn begin_held_contact_variation(&mut self,
        budget: crate::hnn::word::variation::VariationBudget,
    ) -> Result<crate::hnn::word::variation::VariationReading,HnnError> {
        self.begin_contact_variation(budget,false)
    }

    /// Admit continuing sensitivity through actual contact publications. Applied increments
    /// are declared exterior controls of the realized factor-translation action, with P=I;
    /// the learner's selection/rounding policy is not differentiated. No primal state resets.
    pub fn begin_continuing_contact_variation(&mut self,
        budget:crate::hnn::word::variation::VariationBudget,
    ) -> Result<crate::hnn::word::variation::VariationReading,HnnError> {
        self.begin_contact_variation(budget,true)
    }

    fn begin_contact_variation(&mut self,
        budget:crate::hnn::word::variation::VariationBudget,translations:bool,
    ) -> Result<crate::hnn::word::variation::VariationReading,HnnError> {
        self.admit_exact_current()?;
        if self.opens != Opens::OnMotion || !self.pending.is_empty() || !self.staged.is_empty() {
            return Err(HnnError::Unadmitted {
                reason:"the held contact variation starts on a continuing current without pending or staged returns",
            });
        }
        let held = crate::hnn::word::variation::HeldContactVariation::begin(
            &self.field,&self.constitution,&self.current,self.carried.as_ref(),budget,)?;
        let held = if translations { held.with_realized_translations()? } else { held };
        let reading = held.reading().clone();
        self.held_contact_variation = Some(held);
        Ok(reading)
    }

    pub fn held_contact_variation(&self,) -> Option<&crate::hnn::word::variation::HeldContactVariation> {
        self.held_contact_variation.as_ref()
    }

    /// Declare a new prospective response without replacing the continuing recorded medium.
    /// The caller explicitly ended any earlier differential future. Zero initial columns bind
    /// the present canonical configuration, not its old history or the rounded opened point.
    pub fn begin_recorded_contact_translation_scope(
        &mut self,
        budget: crate::hnn::word::variation::VariationBudget,
    ) -> Result<crate::hnn::word::variation::VariationReading, HnnError> {
        self.admit_recorded_contact_current()?;
        if self.opens != Opens::OnMotion || !self.pending.is_empty() || !self.staged.is_empty()
            || self.held_contact_variation.is_some()
        {
            return Err(HnnError::Unadmitted {
                reason: "a new recorded response requires an explicitly absent prior differential and no outstanding returns",
            });
        }
        let carry = self.carried.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a new recorded response uses the present canonical physical point",
        })?;
        let recording = self.recording.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a new recorded response preserves an already bound recording",
        })?;
        let source_value = self.recorded_continuation_source()?;
        let source = match self.recorded_source.as_ref() {
            Some(super::ingress::RecordedSourceBinding::PresentArc { moment, current })
                if current == &self.current =>
            { moment.clone()
            }
            Some(super::ingress::RecordedSourceBinding::EnteredId { current, .. })
                if current == &self.current =>
            { Arc::new(source_value.clone())
            }
            _ => { return Err(HnnError::Unadmitted {
                reason: "a new recorded response keeps its actual present or entered source frame",
            });
            }
        };
        let mut charts = self.charts.clone();
        let mut prepared = self.prepared_recorded.clone();
        let (word, receipt) = Word::continue_source_received_recorded_prepared(
            &self.field, &self.constitution, &self.current, source, &mut charts,
            carry, recording, &mut prepared,
        )?;
        if &receipt.canonical != carry || &receipt.recording != recording {
            return Err(HnnError::Unadmitted {
                reason: "a prospective response declaration preserves canonical carry and recording without imposition",
            });
        }
        let next = crate::hnn::word::variation::HeldContactVariation::begin_on_canonical_word(
            &word, carry, budget,
            crate::hnn::word::variation::ContactVariationAction::RealizedFactorTranslation,
        )?;
        let reading = next.reading().clone();
        self.held_contact_variation = Some(next);
        Ok(reading)
    }

    /// A new prospective contact/World origin fixes the ORIGINAL canonical native
    /// configuration and actual World state, while retaining every primal/source/recording
    /// coordinate. Any previous differential must have been explicitly ended.
    pub fn begin_recorded_world_contact_translation_scope(
        &mut self,budget:crate::hnn::word::variation::VariationBudget,
    )->Result<crate::hnn::word::variation::VariationReading,HnnError> {
        self.admit_recorded_world_current()?;
        let carry=self.carried.as_ref().expect("admitted canonical point");
        let recording=self.recording.as_ref().expect("admitted recording");
        let world=self.participating_world.as_ref().expect("admitted World");
        let mut charts=self.charts.clone();let mut prepared=self.prepared_recorded.clone();
        let (mut word,receipt)=Word::continue_source_received_recorded_prepared(
            &self.field,&self.constitution,&self.current,self.recorded_continuation_source_arc()?,
            &mut charts,carry,recording,&mut prepared)?;
        word.restore_source_boundary(world.source_boundary().expect("admitted boundary"))?;
        if &receipt.canonical!=carry || &receipt.recording!=recording {
            return Err(HnnError::Unadmitted {
                reason:"a coupled prospective declaration preserves the canonical point and recording without imposition",
            });
        }
        let next=crate::hnn::word::variation::HeldContactVariation::begin_coupled_on_canonical_word(
            &word,carry,world,budget)?;
        let reading=next.reading().clone();
        self.held_contact_variation=Some(next);
        Ok(reading)
    }

    /// Admit one finite differential grain on the actual recorded continuation point. The
    /// temporary zero-tick Word validates its canonical source/carry/recording opening using
    /// cloned chart owners; only the held contemporary J is published after all checks pass.
    pub fn declare_finite_contact_error_future(
        &mut self,
        grain: Rat,
        envelopes: Vec<EndChange>,
    ) -> Result<crate::hnn::word::variation::VariationReading, HnnError> {
        self.declare_finite_contact_error_with(grain, |_, _, _| Ok(envelopes))
    }

    /// A full shaped error box in the actual native state/raw-parameter reference units.
    /// `radius * state_quantum_i / raw_unit_j` is its component bound; the independently
    /// declared differential grain remains the codec mesh. This is an admitted error domain,
    /// not a forecast, amplitude bound or promise that future material actions fit it.
    pub fn declare_finite_contact_error_box(
        &mut self, grain: Rat, radius: Rat,
    ) -> Result<crate::hnn::word::variation::VariationReading, HnnError> {
        if !radius.is_positive() {
            return Err(HnnError::Unadmitted {
                reason: "a finite native error box declares a positive reference-unit radius",
            });
        }
        self.declare_finite_contact_error_with(grain, |word, state_units, raw_units| {
            let shape = word.reception_end()?.change;
            let recorded = word.recording_carry()?.ring();
            raw_units.iter().map(|raw_unit| {
                let mut envelope = shape.clone();
                for (value, unit) in envelope.storage.iter_mut()
                    .chain(envelope.arrivals.iter_mut().flatten())
                    .chain(envelope.states.iter_mut().flatten())
                    .chain(envelope.resonators.iter_mut().flatten().flatten()).flatten()
                    .zip(state_units)
                {
                    *value = &radius * unit / raw_unit;
                }
                if let Some(state) = &mut envelope.resonators[recorded] {
                    for value in state.iter_mut().flatten() { *value = Rat::zero(); }
                }
                Ok(envelope)
            }).collect()
        })
    }

    fn declare_finite_contact_error_with(
        &mut self, grain: Rat,
        envelopes: impl FnOnce(&Word<'_>, &[Rat], &[Rat]) -> Result<Vec<EndChange>, HnnError>,
    ) -> Result<crate::hnn::word::variation::VariationReading, HnnError> {
        if self.participating_world.is_some() {
            self.admit_recorded_coupled_world_current()?;
        } else { self.admit_recorded_contact_current()?; }
        if self.opens != Opens::OnMotion || !self.pending.is_empty() || !self.staged.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "a finite contact error future is declared at a recorded point without pending or staged returns",
            });
        }
        let held = self.held_contact_variation.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a finite error future refines an already admitted contemporary contact variation",
        })?;
        let carry = self.carried.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a finite contact error future binds its actual carried canonical point",
        })?;
        let recording = self.recording.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a finite contact error future binds its actual immutable recording",
        })?;
        if !held.matches(&self.constitution, carry) {
            return Err(HnnError::Unadmitted {
                reason: "a finite contact error future remains bound to its actual canonical carried point",
            });
        }
        let source_value = self.recorded_continuation_source()?;
        let source = match self.recorded_source.as_ref() {
            Some(super::ingress::RecordedSourceBinding::PresentArc { moment, current })
                if current == &self.current =>
            {
                moment.clone()
            }
            Some(super::ingress::RecordedSourceBinding::EnteredId { current, .. })
                if current == &self.current =>
            {
                Arc::new(source_value.clone())
            }
            _ => {
                return Err(HnnError::Unadmitted {
                    reason: "a finite contact error future uses the actual present or entered recorded source and frame",
                });
            }
        };
        let mut charts = self.charts.clone();
        let mut prepared = self.prepared_recorded.clone();
        let (mut word, receipt) = Word::continue_source_received_recorded_prepared(
            &self.field,
            &self.constitution,
            &self.current,
            source,
            &mut charts,
            carry,
            recording,
            &mut prepared,
        )?;
        if let Some(world)=&self.participating_world {
            word.restore_source_boundary(world.source_boundary().expect("admitted coupled boundary"))?;
        }
        if &receipt.canonical != carry || &receipt.recording != recording {
            return Err(HnnError::Unadmitted {
                reason: "the zero-tick recorded source opening preserves the canonical carry and recording",
            });
        }
        let (state_quantum, raw_basis_units) = held.finite_error_reference_units(&word)?;
        let envelopes = envelopes(&word, &state_quantum, &raw_basis_units)?;
        let next = held.clone().with_finite_error_future(
            &word,
            state_quantum,
            raw_basis_units,
            grain,
            envelopes,
            Some(recording.ring()),
        )?;
        let reading = next.reading().clone();
        self.held_contact_variation = Some(next);
        Ok(reading)
    }

    /// Explicitly end this differential future while keeping the physical current. Starting
    /// another prospective domain later grants no derivative through this discarded one.
    pub fn end_held_contact_variation(&mut self,) -> Option<crate::hnn::word::variation::VariationReading> {
        self.held_contact_variation.take().map(|held| held.reading().clone())
    }

    /// Lawful irreversible forgetting of the declared receiving chart and its
    /// prospective material response, at a boundary without outstanding returns.
    /// Unlike a full-J restart this deliberately ends the earlier comparison future.
    /// It permits the existing primal/recording cold passage serialization without
    /// silently omitting columns or weakening that owner's active-J refusal.
    pub fn forget_receiving_response(&mut self) -> Result<ForgottenReceivingResponse, HnnError> {
        self.admit_recorded_contact_current()?;
        if !self.pending.is_empty() || !self.staged.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "receiving response is forgotten only without outstanding comparison returns",
            });
        }
        let variation = self.held_contact_variation.take();
        let source = self.recorded_source.take().map(|binding| match binding {
            ingress::RecordedSourceBinding::EnteredId { moment, current } => {
                ForgottenRecordedSource::Entered { moment, current }
            }
            ingress::RecordedSourceBinding::PresentArc { moment, current } => {
                ForgottenRecordedSource::Present { moment, current }
            }
        });
        Ok(ForgottenReceivingResponse {
            chart: self.receiving_chart.take(),
            variation: variation.as_ref().map(|held| held.reading().clone()),
            action: variation.as_ref().map(|held| held.action()),
            linearization: variation.as_ref().map(|held| held.linearization()),
            source,
        })
    }

    pub(crate) fn admit_receiving_view(&self, field: &Field) -> Result<(), HnnError> {
        if field != &self.field || self.opens != Opens::OnMotion {
            return Err(HnnError::Unadmitted {
                reason: "a physical receiving view keeps the same field and continuing admitted future",
            });
        }
        Ok(())
    }

    pub(crate) fn admit_receiving_chart(&self, chart: &Encoded) -> Result<(), HnnError> {
        if !chart.is_empty() || self.receiving_chart.as_ref().is_some_and(|old| old != chart) {
            return Err(HnnError::Unadmitted {
                reason: "the receiving view keeps the complete cell-free producing chart",
            });
        }
        Ok(())
    }

    pub(crate) fn receiving_chart(&self) -> Option<&Encoded> { self.receiving_chart.as_ref() }

    /// Publish an actual affine observer translation at the already published blind crossing.
    /// It executes no second Word and preserves every current/tangent value and clock.
    /// The receiving-only consumer supplies native deposited material; the full propagation
    /// and canonical-state equality is checked before its exceptional publication is admitted.
    pub(crate) fn publish_receiving_translation(
        &mut self, material:Constitution, point:HolonState<ReceptionCarry>, chart:&Encoded,
    ) -> Result<Option<crate::hnn::word::variation::VariationReading>,HnnError> {
        if self.carried.as_ref()!=Some(&point.configuration) {
            return Err(HnnError::Unadmitted {
                reason:"an observer translation keeps the already executed full blind current",
            });
        }
        let old_ops = crate::hnn::propagation::Operands::exact_at_cut(&self.field,&self.constitution,&self.current,)?;
        let new_ops = crate::hnn::propagation::Operands::exact_at_cut(&self.field,&material,&self.current)?;
        if old_ops != new_ops
            || crate::hnn::word::PowerForm::read(&self.field,&self.constitution,&self.current)?
                != crate::hnn::word::PowerForm::read(&self.field,&material,&self.current)?
        {
            return Err(HnnError::Unadmitted {
                reason:"an observer translation changes no producing propagation or physical power form",
            });
        }
        let variation = self.held_contact_variation.as_ref().map(|held| {
            held.rebound_receiving(&self.field,&self.current,&material,&point.configuration)
            }
        ).transpose()?;
        if let Some(old)=self.held_contact_variation.as_ref().filter(|held|held.world_columns().is_some()) {
            let world=self.participating_world.as_ref().ok_or(HnnError::Unadmitted {
                reason:"a coupled receiving translation retains its actual acknowledged World"})?;
            old.admit_coupled_world(world)?;
            variation.as_ref().ok_or(HnnError::Unadmitted {
                reason:"a receiving translation cannot discard the coupled future"})?.admit_coupled_world(world)?;
        }
        let reading = variation.as_ref().map(|held| held.reading().clone());
        self.publish_reception_with_variation_kind(Some(material),point,None,None,chart,variation,true,false,)?;
        Ok(reading)
    }

    /// The native return publishes a library Holon point, with its real producing commit.
    /// This is the wave/descriptor configuration chart; it is not a proof that the continuous
    /// Field::holarchy storage chart includes the arriving-wave delay coordinates (#62).
    ///
    /// All fallible reads use detached candidate charts/ledger. A receiving-view code length is
    /// never added to the Reference ledger: only its one bounded Arrived operand is reread there.
    pub(crate) fn publish_reception(
        &mut self,
        material: Option<Constitution>,
        point: HolonState<ReceptionCarry>,
        charts: Option<Charts>,
        error: Option<EndChange>,
        chart: &Encoded,
    ) -> Result<(), HnnError> {
        self.publish_reception_with_variation(material,point,charts,error,chart,None)
    }

    pub(crate) fn publish_reception_with_variation(
        &mut self,
        material: Option<Constitution>,
        point: HolonState<ReceptionCarry>,
        charts: Option<Charts>,
        error: Option<EndChange>,
        chart: &Encoded,
        variation: Option<crate::hnn::word::variation::HeldContactVariation>,
    ) -> Result<(), HnnError> {
        self.publish_reception_with_variation_kind(material,point,charts,error,chart,variation,false,false,)
    }

    /// Publish the actual complete-tick recorded point, its immutable port law and
    /// its bounded columns as one transaction. All recording checks precede the
    /// detached ordinary publication checks; the final recording assignment cannot
    /// fail. Unsupported material changes therefore leave all three owners intact.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn publish_recorded_reception_with_variation(
        &mut self,
        material: Option<Constitution>,
        point: HolonState<ReceptionCarry>,
        charts: Option<Charts>,
        error: Option<EndChange>,
        chart: &Encoded,
        recording: crate::hnn::word::RecordingCarry,
        variation: Option<crate::hnn::word::variation::HeldContactVariation>,
        source: crate::hnn::word::continuation::RecordedSourceOperand,
    ) -> Result<(), HnnError> {
        self.publish_recorded_reception_on(
            material, point, charts, error, chart, recording, variation, source, false,
        )
    }

    pub(crate) fn publish_recorded_world_reception(
        &mut self,
        point: HolonState<ReceptionCarry>,
        chart: &Encoded,
        recording: crate::hnn::word::RecordingCarry,
        source: crate::hnn::word::continuation::RecordedSourceOperand,
    ) -> Result<(), HnnError> {
        self.publish_recorded_reception_on(
            None, point, None, None, chart, recording, None, source, true,
        )
    }

    pub(crate) fn publish_recorded_coupled_world_reception(
        &mut self,point:HolonState<ReceptionCarry>,chart:&Encoded,
        recording:crate::hnn::word::RecordingCarry,
        variation:crate::hnn::word::variation::HeldContactVariation,
        source:crate::hnn::word::continuation::RecordedSourceOperand,
    )->Result<(),HnnError> {
        self.publish_recorded_reception_on(None,point,None,None,chart,recording,
            Some(variation),source,true)
    }

    #[allow(clippy::too_many_arguments)]
    fn publish_recorded_reception_on(
        &mut self,
        material: Option<Constitution>,
        point: HolonState<ReceptionCarry>,
        charts: Option<Charts>,
        error: Option<EndChange>,
        chart: &Encoded,
        recording: crate::hnn::word::RecordingCarry,
        variation: Option<crate::hnn::word::variation::HeldContactVariation>,
        source: crate::hnn::word::continuation::RecordedSourceOperand,
        world: bool,
    ) -> Result<(), HnnError> {
        self.prepare_recorded_reception_on(material,point,charts,error,chart,recording,
            variation,source,world)?.commit();
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_recorded_reception_on(
        &mut self,
        material: Option<Constitution>,
        point: HolonState<ReceptionCarry>,
        charts: Option<Charts>,
        error: Option<EndChange>,
        chart: &Encoded,
        recording: crate::hnn::word::RecordingCarry,
        variation: Option<crate::hnn::word::variation::HeldContactVariation>,
        source: crate::hnn::word::continuation::RecordedSourceOperand,
        world: bool,
    ) -> Result<cohort::PreparedRecordedReceptionPublication<'_>, HnnError> {
        if world {
            self.admit_recorded_point()?;
            match (&self.held_contact_variation,&variation) {
                (None,None)=>{},
                (Some(old),Some(next))=>{
                    let world=self.participating_world.as_ref().ok_or(HnnError::Unadmitted {
                        reason:"a coupled publication acknowledges its actual participating World",
                    })?;
                    if !old.same_coupled_origin(next) {
                        return Err(HnnError::Unadmitted {
                            reason:"coupled publication preserves the same prospective origin and parameter domain",
                        });
                    }
                    next.admit_coupled_world(world)?;
                },
                _=>return Err(HnnError::Unadmitted {
                    reason:"World publication cannot install or discard an admitted differential",
                }),
            }
            if self
                    .participating_world
                    .as_ref()
                    .is_none_or(|w| w.native_tick().ok() != Some(point.configuration.ticks))
            {
                return Err(HnnError::Unadmitted {
                    reason: "the native recorded point acknowledges the actual World crossing with no fabricated derivative",
                });
            }
        } else {
            self.admit_recorded_contact_current()?;
        }
        let next = material.as_ref().unwrap_or(&self.constitution);
        let ring = recording.ring();
        if recording.ticks() != point.configuration.ticks
            || !self.field.sources().contains(&ring)
            || recording.coordinate() >= self.field.ring(ring).width()
            || next.resonator(ring) != self.constitution.resonator(ring)
            || next.resonator(ring) != Some(recording.operands().material())
            || recording.operands().admittance() != self.field.ring(ring).admittance()
            || recording.operands().hop() != self.field.step()
        {
            return Err(HnnError::Unadmitted {
                reason: "recorded publication keeps its actual crossing and immutable recording law",
            });
        }
        if let Some(old) = &self.recording {
            if old.ring() != ring || old.coordinate() != recording.coordinate()
                || old.lattice() != recording.lattice() || old.operands() != recording.operands()
                || recording.ticks() < old.ticks()
            {
                return Err(HnnError::Unadmitted {
                    reason: "recorded publication keeps the declared port, lattice and operands",
                });
            }
        }
        let state = recording.state();
        if point.configuration.change.resonators.get(ring).and_then(Option::as_ref)
            .is_none_or(|[q,w]| q != state[0] || w != state[1])
        {
            return Err(HnnError::Unadmitted {
                reason: "recorded publication keeps the actual port state in the joined current",
            });
        }
        let source = self.prepare_recorded_source_publication(source, next, &recording, &point.configuration,)?;
        let common=publication::PreparedReceptionPublication::prepare(
            self, material, point, charts, error, chart, variation, false, true,
        )?;
        Ok(cohort::PreparedRecordedReceptionPublication::new(common,recording,source))
    }

    fn publish_reception_with_variation_kind(
        &mut self,
        material: Option<Constitution>,
        point: HolonState<ReceptionCarry>,
        charts: Option<Charts>,
        error: Option<EndChange>,
        chart: &Encoded,
        variation: Option<crate::hnn::word::variation::HeldContactVariation>,
        receiving_translation:bool,
        recorded_initialization:bool,
    ) -> Result<(), HnnError> {
        publication::PreparedReceptionPublication::prepare(
            self, material, point, charts, error, chart, variation,
            receiving_translation, recorded_initialization,
        )?.commit();
        Ok(())
    }

    pub(crate) fn carry_error_bits(&self) -> u64 {
        self.carried_error.as_ref().map_or(0, |e| { coefficients(e)
            .filter(|x| !x.is_zero()).map(|x| x.numer().bits() + x.denom().bits()).sum()
        })
    }

    /// A native receiver stages its chart operations before publication.
    pub(crate) fn reception_charts(&self) -> Charts { self.charts.clone() }

    pub(crate) fn reception_prepared_operands(&self) -> crate::hnn::propagation::PreparedOperands {
        self.prepared_recorded.clone()
    }

    /// Only derived coefficients: semantic publication already succeeded. Its next
    /// use independently compares every actual producing dependency.
    pub(crate) fn publish_prepared_operands(&mut self, prepared: crate::hnn::propagation::PreparedOperands,) {
        self.prepared_recorded = prepared;
    }
}

impl Reference {
    /// Construct the common resident on an explicitly declared receiving opening.
    /// This is the existing mount/continued-mount law, including its gluing and shape checks.
    pub(crate) fn mount_receiving(
        field: &Field, current: &Current, material: Constitution, opening: WordOpening,
    ) -> Result<Resident, HnnError> {
        let reference = Self::campaign_one();
        match opening {
            WordOpening::Rest => reference.mount_with(field, current, material),
            WordOpening::Received { carry, absorption: Absorption::Nothing, } =>
                reference.mount_carried(field, current, material, crate::hnn::word::DeclaredCarry::declared(carry),),
            WordOpening::Received { .. } => Err(HnnError::Unadmitted {
                reason: "this receiving view admits the continuing opening without absorption",
            }),
        }
    }
}
