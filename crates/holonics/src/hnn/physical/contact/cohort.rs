//! One acknowledgement of disjoint, complete recorded physical sections.
//!
//! Each member retains its own actual source, point, recording, parameter domain and
//! private execution issuance. Every packet is prepared before shared workspace admission;
//! every numerical result and common publication is admitted before any Resident write.
//! Actual station observations are optional. No material or World authority is manufactured.

use super::*;
use crate::hnn::receiving::ReceivingPhases;
use crate::hnn::word::realization::PhysicalSectionPacket;
use crate::hnn::word::variation::gain::PreparedStationCohort;

/// An exclusively borrowed native occurrence and its already declared complete section.
/// Safe Rust's exclusive borrows certify disjoint writable Residents. Equal numerical
/// openings still receive distinct private native execution issuances.
pub struct RecordedPhysicalCohortMember<'r, 'f> {
    owner: &'r mut PhysicalReceiver<'f>,
    chart: &'r Encoded,
    receiver: &'r ReceiverDeclaration,
    drive: RecordedContactDrive<'r>,
}
impl<'r, 'f> RecordedPhysicalCohortMember<'r, 'f> {
    pub fn supplied(
        owner: &'r mut PhysicalReceiver<'f>,
        chart: &'r Encoded,
        receiver: &'r ReceiverDeclaration,
        wave: &'r MatchedWave,
        from: usize,
    ) -> Self {
        Self {
            owner,
            chart,
            receiver,
            drive: RecordedContactDrive::Supplied { wave, from },
        }
    }
    pub fn free(
        owner: &'r mut PhysicalReceiver<'f>,
        chart: &'r Encoded,
        receiver: &'r ReceiverDeclaration,
    ) -> Self {
        Self {
            owner,
            chart,
            receiver,
            drive: RecordedContactDrive::FreeTermination,
        }
    }

    fn prepare(self, stations: bool) -> Result<PendingMember<'r, 'f>, HnnError> {
        let Self {
            owner,
            chart,
            receiver,
            drive,
        } = self;
        owner.resident.admit_recorded_contact_current()?;
        if !chart.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "a recorded cohort continues its empty bound-source chart",
            });
        }
        if !owner.field.receivers().contains(receiver) {
            return Err(HnnError::Unadmitted {
                reason: "each native cohort member uses its own declared Field receiver",
            });
        }
        let held =
            owner
                .resident
                .held_contact_variation()
                .cloned()
                .ok_or(HnnError::Unadmitted {
                    reason: "a recorded cohort retains an actually admitted contact future",
                })?;
        if held.finite_error_future().is_none() {
            return Err(HnnError::Unadmitted {
                reason: "a physical cohort uses each member's predeclared finite codec",
            });
        }
        let (phases, _) = owner.declaring.declare(
            owner.resident.constitution(),
            owner.resident.current(),
            receiver,
        )?;
        let section = DamagedSection::of_runs(receiver.aperture, chart, Vec::new())?;
        owner.resident.admit_receiving_chart(section.chart())?;
        section.admit_empty_recorded(owner.field, owner.resident.constitution(), &phases)?;
        let input = RecordedContactInput {
            drive,
            bind: None,
            begin: None,
        };
        let source = Arc::new(owner.resident.recorded_continuation_source()?.clone());
        let carry = owner.resident.carried().ok_or(HnnError::Unadmitted {
            reason: "a native cohort member continues its actual canonical point",
        })?;
        let recording = owner.resident.recording().ok_or(HnnError::Unadmitted {
            reason: "a native cohort member continues its actual bound recording",
        })?;
        let mut charts = owner.resident.reception_charts();
        // This coefficient cache is only scratch. No new cache is installed before
        // semantic publication; its constructor follows the same ordinary native opener.
        let mut prepared = owner.resident.reception_prepared_operands();
        let (mut word, opened) = Word::continue_source_received_recorded_prepared(
            owner.field,
            owner.resident.constitution(),
            owner.resident.current(),
            source,
            &mut charts,
            carry,
            recording,
            &mut prepared,
        )?;
        // The complete immutable packet keeps the actual operands. Drop scratch cache
        // before the simultaneous packet/backend admission; no decoded cache is retained.
        drop(prepared);
        let ticks = phases.junction_steps();
        let physical_input = match input.drive {
            RecordedContactDrive::Supplied { wave, from } => Some((wave, from)),
            RecordedContactDrive::FreeTermination => None,
        };
        let mut packet =
            held.mint_recorded_cohort_packet(&mut word, ticks, &phases, physical_input)?;
        let station = if stations {
            let opening = held.opened(&word)?;
            Some(held.prepare_recorded_cohort_stations(
                &word,
                &mut packet,
                &opening,
                &phases,
                held.station_response_budget(),
            )?)
        } else {
            None
        };
        let input = input.scope(word.opened_at(), ticks);
        Ok(PendingMember {
            owner,
            word,
            packet,
            held,
            charts,
            chart: section.chart().clone(),
            opening: opened.source.source,
            opening_split: opened.source.split,
            opening_error: Some(opened.source.error),
            input,
            phases,
            station,
        })
    }
}

struct PendingMember<'r, 'f> {
    owner: &'r mut PhysicalReceiver<'f>,
    word: Word<'f>,
    packet: PhysicalSectionPacket<'f>,
    held: HeldContactVariation,
    charts: Charts,
    chart: Encoded,
    opening: SourceOpeningReceipt,
    opening_split: Rat,
    opening_error: Option<EndChange>,
    input: RecordedPassageScope,
    phases: ReceivingPhases,
    station: Option<PreparedStationCohort>,
}
fn add(total: &mut u64, bits: u64) -> Result<(), HnnError> {
    *total = total.checked_add(bits).ok_or(HnnError::CountOverflow)?;
    Ok(())
}

fn add_ratio(bits: &mut u64, x: &Rat) -> Result<(), HnnError> {
    add(
        bits,
        x.numer()
            .bits()
            .checked_add(x.denom().bits())
            .ok_or(HnnError::CountOverflow)?,
    )
}
fn add_count(bits: &mut u64, n: usize) -> Result<(), HnnError> {
    add(bits, u64::from(usize::BITS - n.leading_zeros()) + 1)
}

/// Actual station observations of an acknowledged independent passage. The response
/// is read-only data. Observer-only refusal is NoScore beside the completed physical
/// passage; it issues no comparison or material return. Peer exchange is a separate causal
/// interaction, never a parameter average or a common clock imposed on these members.
#[derive(Debug)]
pub struct RecordedPhysicalStationCohortReception {
    pub passage: RecordedContactBlindReception,
    pub boundary: PhysicalBoundary,
    pub station_features: Vec<Vec<Rat>>,
    pub response: Result<ContactStationResponse, HnnError>,
}

/// One explicit blind cohort. Every fallible member import and publication precedes
/// every native write. Missing, foreign or reordered images refuse the whole cohort.
pub fn receive_recorded_physical_cohort_blind<'r, 'f>(
    members: Vec<RecordedPhysicalCohortMember<'r, 'f>>,
    realization: &mut dyn ConditionalColumnRealization,
) -> Result<Vec<RecordedContactBlindReception>, HnnError> {
    receive_cohort(members, realization, false)
        .map(|members| members.into_iter().map(|(passage, _)| passage).collect())
}

/// Each member samples its own actual PRE-advance stations under its own phases and
/// source/clock. No sequential single-section fallback or synchronization is performed.
/// Physical/J/runtime/malformed/publication failure publishes none and invalidates the
/// backend; observer-only NoScore completes and acknowledges the valid native passage.
pub fn receive_recorded_physical_cohort_stations<'r, 'f>(
    members: Vec<RecordedPhysicalCohortMember<'r, 'f>>,
    realization: &mut dyn ConditionalColumnRealization,
) -> Result<Vec<RecordedPhysicalStationCohortReception>, HnnError> {
    receive_cohort(members, realization, true).map(|members| {
        members
            .into_iter()
            .map(|(passage, station)| {
                let (boundary, station_features, response) = station
                    .expect("every requested station observation was staged before publication");
                RecordedPhysicalStationCohortReception {
                    passage,
                    boundary,
                    station_features,
                    response,
                }
            })
            .collect()
    })
}

type StationObservation = (
    PhysicalBoundary,
    Vec<Vec<Rat>>,
    Result<ContactStationResponse, HnnError>,
);

fn station_observation(
    p: &PendingMember<'_, '_>,
    receipt: &RecordedContactBlindReception,
    anchors: Vec<Vec<Rat>>,
    mut response: Result<ContactStationResponse, HnnError>,
) -> StationObservation {
    let read = (|| {
        p.phases
            .epochs()
            .enumerate()
            .map(|(station, crossing)| {
                let anchor = anchors.get(station).ok_or(HnnError::WordEnded {
                    ticks: p.word.ticks(),
                })?;
                let feature = p
                    .owner
                    .field
                    .ring(p.phases.ring())
                    .rotate(anchor, &p.owner.resident.current().lift()[p.phases.ring()]);
                Ok((
                    StationRead {
                        station,
                        crossing,
                        tick: p
                            .word
                            .opened_at()
                            .checked_add(crossing)
                            .ok_or(HnnError::CountOverflow)?,
                        read: p.phases.read(
                            p.owner.field,
                            p.owner.resident.constitution(),
                            p.owner.resident.current(),
                            anchor,
                        )?,
                    },
                    feature,
                ))
            })
            .collect::<Result<Vec<_>, HnnError>>()
    })();
    let (reads, features) = match read {
        Ok(reads) => reads.into_iter().unzip(),
        Err(error) => {
            response = Err(error);
            (Vec::new(), Vec::new())
        }
    };
    let prediction = PhysicalRepair {
        cells: vec![
            RepairedCell::Held {
                fibre: (0..p.owner.field.alphabet()).collect(),
                unresolved: Unresolved::UncertifiedDomain
            };
            p.phases.aperture()
        ],
        reads,
        domains: vec![None; p.phases.aperture()],
        opening: receipt.opening.clone(),
        balances: receipt.balances.clone(),
        word: receipt.word.clone(),
        carry: receipt.carry.clone(),
    };
    (
        PhysicalBoundary::of_suffix(&prediction, p.chart.clone(), 0, p.phases.grain(), false),
        features,
        response,
    )
}

fn receive_cohort<'r, 'f>(
    members: Vec<RecordedPhysicalCohortMember<'r, 'f>>,
    realization: &mut dyn ConditionalColumnRealization,
    stations: bool,
) -> Result<Vec<(RecordedContactBlindReception, Option<StationObservation>)>, HnnError> {
    if members.is_empty()
        || !realization.realizes_physical_cohorts()
        || (stations && !realization.realizes_station_cohorts())
    {
        return Err(HnnError::Unadmitted {
            reason: "a native recorded cohort is nonempty and declares its whole requested capability before motion",
        });
    }
    let mut pending = members
        .into_iter()
        .map(|member| member.prepare(stations))
        .collect::<Result<Vec<_>, _>>()?;
    let mut transaction = NativeRealizationTransaction::new(Some(realization));
    let backend = transaction
        .for_execution()
        .expect("the explicit cohort backend");
    let packets = pending.iter().map(|p| &p.packet).collect::<Vec<_>>();
    for (i, packet) in packets.iter().enumerate() {
        if packet.station_plan().is_some() != stations
            || packets[..i]
                .iter()
                .any(|earlier| packet.preparation_key().matches(earlier))
        {
            return Err(HnnError::Unadmitted {
                reason: "each independent cohort member has its own issuance and requested station scope",
            });
        }
    }
    backend.prepare_physical_cohort(&packets)?;
    let mut native_workspace = 0;
    for p in &pending {
        add(&mut native_workspace, p.packet.stored_bits()?)?;
        add(
            &mut native_workspace,
            p.held
                .reading()
                .retained_bits
                .checked_mul(2)
                .ok_or(HnnError::CountOverflow)?,
        )?;
        add(&mut native_workspace, p.charts.bits())?;
        if let Some(station) = &p.station {
            add(&mut native_workspace, station.opening_bits()?)?;
            // Rides captures Field/operands/current/opened_on. Charge a conservative
            // complete numeric context, separately from the actual sampled carriers.
            add(&mut native_workspace, p.owner.resident.state_bits())?;
            add(&mut native_workspace, p.packet.stored_bits()?)?;
            add(
                &mut native_workspace,
                u64::try_from(p.owner.field.describe(0, 0).len())
                    .map_err(|_| HnnError::CountOverflow)?,
            )?;
        }
    }
    let before_workspace = native_workspace
        .checked_add(backend.additional_bits()?)
        .ok_or(HnnError::CountOverflow)?;
    for p in &pending {
        p.held.admit_recorded_cohort_workspace(before_workspace)?;
    }
    let images = if stations {
        backend
            .execute_physical_station_cohort(&packets)?
            .into_iter()
            .map(|image| {
                let (image, samples) = image.into_parts();
                (image, Some(samples))
            })
            .collect::<Vec<_>>()
    } else {
        backend
            .execute_physical_cohort(&packets)?
            .into_iter()
            .map(|image| (image, None))
            .collect()
    };
    if images.len() != pending.len() {
        return Err(HnnError::Unadmitted {
            reason: "one complete native image is returned for every cohort member",
        });
    }
    let mut result_workspace = native_workspace;
    for (image, samples) in &images {
        add(&mut result_workspace, image.output.stored_bits()?)?;
        if let Some(samples) = samples {
            add(&mut result_workspace, samples.stored_bits()?)?;
        }
    }
    add(&mut result_workspace, backend.additional_bits()?)?;
    for p in &pending {
        p.held.admit_recorded_cohort_workspace(result_workspace)?;
    }
    drop(packets);
    let mut completed = Vec::with_capacity(pending.len());
    let mut successor_bits = 0;
    for (p, (image, samples)) in pending.iter_mut().zip(images) {
        let own = p
            .packet
            .stored_bits()?
            .checked_add(image.output.stored_bits()?)
            .and_then(|b| b.checked_add(p.held.reading().retained_bits))
            .ok_or(HnnError::CountOverflow)?
            .checked_add(
                samples
                    .as_ref()
                    .map(|s| s.stored_bits())
                    .transpose()?
                    .unwrap_or(0),
            )
            .ok_or(HnnError::CountOverflow)?;
        let other = result_workspace
            .checked_add(successor_bits)
            .and_then(|b| b.checked_sub(own))
            .ok_or(HnnError::CountOverflow)?;
        let (next, samples) =
            p.held
                .import_recorded_cohort_image(&mut p.word, &p.packet, image, samples, other)?;
        // The private HeldRun is consumed only as a read. No writable run or
        // comparison authority escapes the actual member's station owner.
        let (next, observed) = match (p.station.take(), samples) {
            (Some(prepared), Some(samples)) => {
                let station = p
                    .held
                    .finish_recorded_cohort_stations(&p.word, &p.packet, prepared, next, samples)?;
                let response = station.response.map(|run| run.response().clone());
                (station.next, Some((station.station_anchors, response)))
            }
            (None, None) => (next, None),
            _ => {
                return Err(HnnError::Unadmitted {
                    reason: "a cohort imports exactly its own station declaration",
                });
            }
        };
        let balances = p.word.field_record().clone();
        let word = WordBalance::of(&p.word.released()?);
        let carry = p.word.reception_end()?;
        let recording = p.word.recording_carry()?;
        let source = p.word.recorded_source_operand()?;
        let receipt = RecordedContactBlindReception {
            opening: p.opening.clone(),
            opening_split: p.opening_split.clone(),
            opening_error: p.opening_error.clone(),
            balances,
            word,
            carry: carry.clone(),
            recording: recording.clone(),
            variation: next.reading().clone(),
            full_ticks: p.packet.ticks(),
            input: p.input.clone(),
        };
        if !receipt.closes() {
            return Err(HnnError::Unadmitted {
                reason: "every complete cohort member closes its actual work and clocks",
            });
        }
        let observation =
            observed.map(|(anchors, response)| station_observation(p, &receipt, anchors, response));
        if let Some((boundary, features, response)) = &observation {
            for x in features.iter().flatten() {
                add_ratio(&mut successor_bits, x)?;
            }
            for station in boundary.readings() {
                for n in [station.station, station.crossing, station.tick] {
                    add_count(&mut successor_bits, n)?;
                }
                for x in station.read.logits.iter().chain(&station.read.phases) {
                    add_ratio(&mut successor_bits, x)?;
                }
                for cell in &station.read.cells {
                    add(
                        &mut successor_bits,
                        cell.carry
                            .bits()
                            .checked_add(1)
                            .ok_or(HnnError::CountOverflow)?,
                    )?;
                    add(
                        &mut successor_bits,
                        u64::from(u64::BITS - cell.phase.leading_zeros()) + 1,
                    )?;
                    add_ratio(&mut successor_bits, &cell.fibre)?;
                }
            }
            if let Ok(response) = response {
                add(&mut successor_bits, response.matrix_bits)?;
                for x in response.window_energies.iter().flatten().flatten() {
                    add_ratio(&mut successor_bits, x)?;
                }
                for x in response.current.lift() {
                    add(
                        &mut successor_bits,
                        x.bits().checked_add(1).ok_or(HnnError::CountOverflow)?,
                    )?;
                }
                for n in response
                    .station_ticks
                    .iter()
                    .copied()
                    .chain([response.opened_at, response.receiver])
                {
                    add_count(&mut successor_bits, n)?;
                }
                for coordinate in &response.coordinates {
                    for n in [
                        coordinate.contact,
                        coordinate.family,
                        coordinate.row,
                        coordinate.column,
                    ] {
                        add_count(&mut successor_bits, n)?;
                    }
                }
            }
        }
        add(&mut successor_bits, next.reading().retained_bits)?;
        completed.push((next, carry, recording, source, receipt, observation));
    }
    let publication_workspace = result_workspace
        .checked_add(successor_bits)
        .ok_or(HnnError::CountOverflow)?;
    for (next, ..) in &completed {
        next.admit_recorded_cohort_workspace(publication_workspace)?;
    }
    let mut publications = Vec::with_capacity(pending.len());
    let mut receipts = Vec::with_capacity(pending.len());
    for (index, (p, (next, carry, recording, source, receipt, observation))) in
        pending.into_iter().zip(completed).enumerate()
    {
        #[allow(unused_mut)]
        let mut point = HolonState::at(carry, p.owner.resident.constitution().commit());
        #[cfg(test)]
        if REFUSE_COHORT_PUBLICATION.with(|n| n.get() == Some(index)) {
            point.configuration.ticks += 1;
        }
        #[cfg(not(test))]
        let _ = index;
        publications.push(p.owner.resident.prepare_recorded_cohort_publication(
            point, p.charts, &p.chart, recording, next, source,
        )?);
        receipts.push((receipt, observation));
    }
    for publication in publications {
        publication.commit();
    }
    backend.acknowledge_physical_cohort();
    transaction.acknowledged();
    Ok(receipts)
}

#[cfg(test)]
std::thread_local! {
    static REFUSE_COHORT_PUBLICATION:std::cell::Cell<Option<usize>>=const {std::cell::Cell::new(None)};
}

#[cfg(test)]
mod tests {
    use crate as holonics;
    include!("../../../../tests/native_physical_cohort.rs");

    #[test]
    fn late_second_publication_refusal_keeps_every_native_owner_and_no_ack() {
        let (field, theta, current, chart, wave) = fixture(2);
        let receiver = &field.receivers()[0];
        let mut a = mounted(&field, &theta, &current, &chart, &wave, 1);
        let mut b = mounted(&field, &theta, &current, &chart, &wave, 1);
        let before = (state(&a), state(&b));
        let ticks = a.declared_contact_steps(receiver).unwrap();
        let mut backend = ReferenceCohort::default();
        struct Clear;
        impl Drop for Clear {
            fn drop(&mut self) {
                super::REFUSE_COHORT_PUBLICATION.with(|n| n.set(None));
            }
        }
        let clear = Clear;
        super::REFUSE_COHORT_PUBLICATION.with(|n| n.set(Some(1)));
        let result = receive_recorded_physical_cohort_blind(
            vec![
                RecordedPhysicalCohortMember::supplied(&mut a, &chart, receiver, &wave, ticks),
                RecordedPhysicalCohortMember::free(&mut b, &chart, receiver),
            ],
            &mut backend,
        );
        drop(clear);
        assert!(
            matches!(
                result,
                Err(HnnError::Unadmitted {
                    reason: "recorded publication keeps its actual crossing and immutable recording law"
                })
            ),
            "the valid imported image fails at the actual second publisher"
        );
        assert_eq!((state(&a), state(&b)), before);
        assert_eq!(
            (
                backend.prepared,
                backend.executed,
                backend.acknowledged,
                backend.invalidated
            ),
            (1, 1, 0, 1)
        );
        // A subsequent NEW native issue proceeds only after actual preparation;
        // the failed cohort never made the backend's former result available.
        let result = receive_recorded_physical_cohort_blind(
            vec![
                RecordedPhysicalCohortMember::supplied(&mut a, &chart, receiver, &wave, ticks),
                RecordedPhysicalCohortMember::free(&mut b, &chart, receiver),
            ],
            &mut backend,
        )
        .unwrap();
        assert!(result.iter().all(|r| r.closes()));
        assert_eq!(
            (
                backend.prepared,
                backend.executed,
                backend.acknowledged,
                backend.invalidated
            ),
            (2, 2, 1, 1)
        );
    }
    #[test]
    fn late_second_station_publication_refusal_keeps_the_entire_cohort() {
        let (field, theta, current, chart, wave) = fixture(2);
        let receiver = &field.receivers()[0];
        let mut a = mounted(&field, &theta, &current, &chart, &wave, 1);
        let mut b = mounted(&field, &theta, &current, &chart, &wave, 1);
        let before = (state(&a), state(&b));
        let ticks = a.declared_contact_steps(receiver).unwrap();
        let mut backend = ReferenceCohort::default();
        struct Clear;
        impl Drop for Clear {
            fn drop(&mut self) {
                super::REFUSE_COHORT_PUBLICATION.with(|n| n.set(None));
            }
        }
        let clear = Clear;
        super::REFUSE_COHORT_PUBLICATION.with(|n| n.set(Some(1)));
        let result = receive_recorded_physical_cohort_stations(
            vec![
                RecordedPhysicalCohortMember::supplied(&mut a, &chart, receiver, &wave, ticks),
                RecordedPhysicalCohortMember::free(&mut b, &chart, receiver),
            ],
            &mut backend,
        );
        drop(clear);
        assert!(matches!(
            result,
            Err(HnnError::Unadmitted {
                reason: "recorded publication keeps its actual crossing and immutable recording law"
            })
        ));
        assert_eq!((state(&a), state(&b)), before);
        assert_eq!(
            (
                backend.prepared,
                backend.executed,
                backend.acknowledged,
                backend.invalidated
            ),
            (1, 1, 0, 1)
        );
    }
}
