//! Exterior, bounded corpus arrivals on one continuing HNN resident.
//!
//! Usage: `athena_corpus declaration.tsv arrivals.tsv B_Theta pending_capacity fetch_samples variation_ratios variation_bits variation_column_ticks`
//!
//! The declaration file contains one `key<TAB>exact-value` per line. Required keys:
//! `audio_period`, `text_period`, `receiver_period`, `audio_admittance`, `text_admittance`,
//! `receiver_admittance`, `contact_admittance`, `audio_exponent`, `text_exponent`, `step`,
//! `audio_capacity`, `audio_stiffness`, `audio_dissipation`, `recording_lattice`, `aperture`,
//! `tolerance`, `context_depth`, `prior_mass`, `receiving_prior`, `crib_window`, `crib_offset`,
//! `population`, `exponent_grain`. No resource ceiling or corpus length is silently selected.
//! Optional `initial_state` names existing native `ContinuingState` text, relative to this
//! declaration file. Its whole material/current/recording/clock is mounted by the existing owner
//! on the same declared field and budget, with all that owner's admission checks. No legacy
//! decoder is provided. Authored seeds, initial patterns and inherited material are legitimate
//! declared initialization; they are neither compulsory nor observed target truth. The default
//! fresh zero-R founding is a correctness diagnostic, not a ban on initialization.
//!
//! Optional `response_scope_words` declares the finite prospective differential domain in actual
//! native Words, independently of target/prediction. Ending it preserves the complete physical
//! medium and source; the next response has a new zero-column canonical origin. Optional paired
//! `differential_grain` and `differential_radius` install the existing finite codec once per scope;
//! radius is in actual native state/raw-parameter reference units, not an amplitude bound.
//! Optional `material_returns=observe` reads the SAME produced faces/ratio at the declared
//! receiver frame, returns no material covector, and still attempts every valid training packet
//! intake. It is the matched native observation control. `score` held counterparts stay exterior:
//! they may read actual pressure/free Word faces but never answer a native material comparison or
//! enter a source moment. Their packet extent is a supervised horizon, not autonomous length.
//! Exact N/D remains default. The first fresh recorded Word necessarily binds its native source
//! before this public point installer can run, so that Word retains its exact response.
//!
//! Arrival lines are explicitly ordered and recording-clock-relative (not a privileged common
//! clock, inferred transcript timing or phoneme alignment):
//!
//! ```text
//! pressure<TAB>source-id<TAB>train|held<TAB>recording-tick<TAB>s16le-path<TAB>sample-offset<TAB>sample-count
//! text<TAB>source-id<TAB>train<TAB>recording-tick<TAB>comma-separated-boundary-labels<TAB>comma-separated-comparison-flags[<TAB>prefix]
//! score<TAB>source-id<TAB>held<TAB>recording-tick<TAB>comma-separated-boundary-labels<TAB>comma-separated-comparison-flags
//! source<TAB>source-id<TAB>train<TAB>recording-tick<TAB>comma-separated-boundary-labels<TAB>observed|authored|inherited
//! ```
//!
//! Paths are relative to the arrival file. PCM amplitudes use the declared s16le chart `sample /
//! 2^15`. The text counterpart arrives through the existing `DrivenEntrance` as an observed
//! consequence, after the complete pressure span's last blind boundary. Pair identity and order
//! are supplied; no within-utterance time or phoneme alignment is inferred. File fetches never open Words. A pressure
//! arrival must contain complete declared receiver Words; a remainder is refused, not padded or
//! dropped. One resident/constitution and bounded contact differential continues through every
//! supplied varied source, with train/held identities and pressure paths disjoint. Held targets do
//! not enter it. `text` immediately follows its own pressure arrival and its clock is the actual
//! ended recording clock. Its flags declare the actual receiver partition, not phoneme positions.
//! Default text delivery admits the WHOLE packet to native information intake, independently of
//! prediction/comparison/publication. Flags declare requested comparison occurrences across the
//! whole packet. Its first region answers the actual last pressure Word; each requested suffix
//! region answers a new receiver-declared Word on the explicitly connected matched termination.
//! These free Words fetch no PCM. Their finite count comes from the delivered packet extent,
//! not audio alignment, phoneme timing, a teaching phase or an autonomous stopping law.
//! Explicit `prefix` accepts A flags and limits this comparison request to region `0..A`; whole
//! native packet intake still proceeds. Actual compared and unscored extents are reported.
//! `source` admits an explicitly declared unscored/authored/inherited packet through the identical
//! native ingress after a real recording and contact differential exist. Initialization/observed
//! information is not privileged semantic truth. Held targets never enter either route.
//!
//! This consumer declares the ordinary recorded RingWord specialization from its actual field.
//! Each supplied counterpart issues the actual complete-full-tick contact comparison. Issued,
//! refused and landed responses are reported separately; traversal alone is not learning. The
//! native sparse owner retains A actual stations; absent tail targets have no class/phase. The same comparison may bootstrap an
//! initially zero receiving map; actual receiving-map movement and contact-factor movement are
//! reported separately, never inferred from normalization statistics or a changed commit. Zero supplied
//! pressure still runs free evolution with the retained medium. No source clock is reset and no
//! ordinary unsupported ingest is run while its contact differential is active. The separately
//! admitted native source ingress transports its actual point/J at zero pressure ticks, and its
//! bound continuation never freshly imposes that source. Carry-out/refusal leaves explicit actual
//! prefix/suffix accounting. A response/observer/comparison/publication refusal stops further
//! response Words; remaining occurrences are projected NoScore and valid whole information intake
//! still proceeds. Complete response coverage is reported only for actual issued regions, with
//! their clocks, sparse tail and material response. Useful transcription and autonomous length
//! remain open.

#![allow(clippy::disallowed_types, clippy::disallowed_methods,
    reason = "this exterior corpus boundary owns file input; the HNN machinery owns none")]

use std::collections::BTreeMap;
use std::cell::OnceCell;
use std::error::Error;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Instant;

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{ContinuingState, Lattice};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, PassageComposition, ReceiverDeclaration};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::physical::contact::{ContactCommunication, RecordedRegionAnswer, RecordedRegionBoundary};
use holonics::hnn::port::MomentId;
use holonics::hnn::ratio::{HolonRatio, PacketPhaseCursor};
use holonics::hnn::propagation::Operands;
use holonics::hnn::reference::{RecordingDeclaration, Reference};
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::input::{ExactChunkSource, MatchedFreeTermination, MatchedInput, PacketInput};
use holonics::hnn::word::variation::VariationBudget;
use holonics::hnn::{Constitution, Current, Field, FieldDeclaration, HnnError, RingDeclaration};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::Rat;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

struct Declaration(BTreeMap<String, String>);

impl Declaration {
    fn read(path: &Path) -> Result<Self, Box<dyn Error>> {
        let mut values = BTreeMap::new();
        for line in BufReader::new(File::open(path)?).lines() {
            let line = line?;
            if line.is_empty() || line.starts_with('#') { continue; }
            let (key, value) = line.split_once('\t').ok_or_else(|| invalid("a declaration is key and exact value"))?;
            if values.insert(key.into(), value.into()).is_some() {
                return Err(invalid(format!("duplicate declaration {key}")).into());
            }
        }
        Ok(Self(values))
    }

    fn take<T: FromStr>(&mut self, key: &str) -> Result<T, Box<dyn Error>> {
        let value = self.0.remove(key).ok_or_else(|| invalid(format!("missing declaration {key}")))?;
        value.parse().map_err(|_| invalid(format!("invalid exact declaration {key}")).into())
    }

    fn field(mut self, budget: u64) -> Result<(Field, Constitution, RecordingDeclaration), Box<dyn Error>> {
        let (audio_period, text_period, receiver_period): (u64, u64, u64) =
            (self.take("audio_period")?, self.take("text_period")?, self.take("receiver_period")?);
        if audio_period < 2 || text_period < 2 || receiver_period < 2 {
            return Err(invalid("the declared two-coordinate contact needs periods at least two").into());
        }
        let text_classes = usize::try_from(text_period)?;
        let ring = |period: u64, lock: Vec<u64>, admittance: Rat| RingDeclaration {
            period, screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
            placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
            lock, reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
            admittance, initial: 0,
        };
        let admittance: Rat = self.take("contact_admittance")?;
        let material_capacity: Rat = self.take("audio_capacity")?;
        let material_stiffness: Rat = self.take("audio_stiffness")?;
        let material_dissipation: Rat = self.take("audio_dissipation")?;
        let recording = RecordingDeclaration {
            ring: 0, coordinate: 0, lattice: Some(Lattice::new(self.take("recording_lattice")?)),
        };
        let field = Field::declare(FieldDeclaration {
            rings: vec![
                ring(audio_period, vec![0], self.take("audio_admittance")?),
                ring(text_period, (1..text_period).collect(), self.take("text_admittance")?),
                ring(receiver_period, vec![0], self.take("receiver_admittance")?),
            ],
            contacts: vec![
                ContactDeclaration { from: 0, to: 2, channel: vec![(0, 0), (1, 1)],
                    admittance: admittance.clone(), exponent: self.take("audio_exponent")? },
                ContactDeclaration { from: 1, to: 2, channel: vec![(0, 0), (1, 1)],
                    admittance, exponent: self.take("text_exponent")? },
            ],
            loops: Vec::new(), sources: vec![0, 1], offsets: Vec::new(), alphabet: text_classes,
            step: self.take("step")?, exponent_grain: self.take("exponent_grain")?,
            receivers: vec![ReceiverDeclaration {
                ring: 2, aperture: self.take("aperture")?, tolerance: self.take("tolerance")?,
                depth: self.take("context_depth")?, prior: StopPrior::half(),
                mass: self.take("prior_mass")?, base: BaseMeasure::Even,
                receiving_prior: self.take("receiving_prior")?,
            }],
            crib: CribDeclaration { window: self.take("crib_window")?, offset: self.take("crib_offset")? },
            population: self.take("population")?, lattice: Default::default(),
        }.by_lattice_rule())?;
        if !self.0.is_empty() {
            return Err(invalid(format!("unused declaration keys: {:?}", self.0.keys().collect::<Vec<_>>())).into());
        }
        let width = field.ring(recording.ring).width();
        let identity = ExactRatMatrix::identity(width)?;
        let material = ResonatorMaterial::new(
            identity.scaled(&material_capacity), identity.scaled(&material_stiffness),
            identity.scaled(&material_dissipation), None,
        )?;
        let theta = Constitution::initial(&field, budget)?.with_ring_resonator(&field, recording.ring, material)?;
        Ok((field, theta, recording))
    }
}

/// Explicit differential disposition, separate from physical/source continuation and labels.
/// A scope boundary ends only its declared prospective parameter response. All actual material,
/// encoding/current, source and recording remain; the next origin asserts no earlier gradient.
struct ResponseScope {
    words: Option<usize>,
    finite: Option<(Rat, Rat)>,
    installed: bool,
    ended_column_ticks: usize,
    ended_basis_images: usize,
}

impl ResponseScope {
    fn read(declaration: &mut Declaration) -> Result<Self, Box<dyn Error>> {
        let words = declaration.0.remove("response_scope_words").map(|n| n.parse::<usize>()).transpose()?;
        if words == Some(0) { return Err(invalid("response_scope_words is positive").into()); }
        let grain = declaration.0.remove("differential_grain").map(|x| x.parse::<Rat>()).transpose()?;
        let radius = declaration.0.remove("differential_radius").map(|x| x.parse::<Rat>()).transpose()?;
        let finite = match (grain, radius) {
            (None, None) => None,
            (Some(g), Some(r)) if g.is_positive() && r.is_positive() => Some((g,r)),
            _ => return Err(invalid("a finite response declares both positive differential_grain and differential_radius in native reference units").into()),
        };
        Ok(Self { words, finite, installed: false, ended_column_ticks: 0, ended_basis_images: 0 })
    }

    fn prepare(&mut self, medium: &mut PhysicalReceiver<'_>, budget: VariationBudget)
        -> Result<(), HnnError>
    {
        if self.words.is_some_and(|maximum| medium.resident().held_contact_variation()
            .is_some_and(|held| held.reading().words >= maximum))
        {
            let old = medium.resident().held_contact_variation().expect("the declared scope exists").reading();
            let work = self.ended_column_ticks.checked_add(old.column_ticks).ok_or(HnnError::CountOverflow)?;
            let images = self.ended_basis_images.checked_add(old.operator_basis_evaluations).ok_or(HnnError::CountOverflow)?;
            let ended = medium.end_held_contact_variation().expect("the declared scope exists");
            self.ended_column_ticks = work;
            self.ended_basis_images = images;
            println!("explicit response scope ended: {ended:?}; physical/source/recording retained; no return through this ended parameter future");
            self.installed = false;
            let started = medium.begin_recorded_contact_translation_scope(budget)?;
            println!("new prospective canonical response origin: {started:?}; fixed configuration, not fixed momentum or historical derivative");
        }
        if !self.installed && medium.resident().held_contact_variation().is_some()
            && let Some((grain, radius)) = &self.finite
        {
            let reading = medium.declare_finite_contact_error_box(grain.clone(), radius.clone())?;
            println!("finite response installed once: grain {grain}; native-reference error radius {radius}; {reading:?}; radius-only domain, no amplitude or indefinite capacity promise");
            self.installed = true;
        }
        Ok(())
    }
}

/// Exterior PCM input. Partial bytes and completed unreturned amplitudes survive an I/O refusal,
/// so the ExactChunkSource error contract does not lose an already fetched prefix.
struct Pcm {
    reader: BufReader<File>,
    remaining: usize,
    bytes: Vec<u8>,
    staged: Vec<Rat>,
}

impl Pcm {
    fn open(path: &Path, offset: usize, count: usize, fetch: NonZeroUsize) -> Result<Self, io::Error> {
        let byte_offset = u64::try_from(offset).ok().and_then(|n| n.checked_mul(2))
            .ok_or_else(|| invalid("PCM source offset exceeds its carrier"))?;
        let capacity = fetch.get().checked_mul(2).ok_or_else(|| invalid("PCM fetch size exceeds its carrier"))?;
        let mut file = File::open(path)?;
        file.seek(SeekFrom::Start(byte_offset))?;
        Ok(Self { reader: BufReader::with_capacity(capacity, file), remaining: count,
            bytes: Vec::new(), staged: Vec::new() })
    }
}

impl ExactChunkSource for Pcm {
    type Error = io::Error;

    fn read_chunk(&mut self, maximum: NonZeroUsize) -> Result<Vec<Rat>, io::Error> {
        let count = maximum.get().min(self.remaining);
        while self.staged.len() < count {
            while self.bytes.len() < 2 {
                let mut byte = [0];
                match self.reader.read(&mut byte)? {
                    0 if self.bytes.is_empty() => {
                        // A short backing file yields an incomplete Word through the adapter.
                        let out = std::mem::take(&mut self.staged);
                        self.remaining -= out.len();
                        return Ok(out);
                    }
                    0 => return Err(invalid("an s16le source ends inside one amplitude")),
                    _ => self.bytes.push(byte[0]),
                }
            }
            let sample = i16::from_le_bytes([self.bytes[0], self.bytes[1]]);
            self.bytes.clear();
            self.staged.push(Rat::new(BigInt::from(sample), BigInt::from(1u32 << 15)));
        }
        self.remaining -= count;
        Ok(std::mem::take(&mut self.staged))
    }
}

fn provenance(
    roles: &mut BTreeMap<String, String>, source: &str, role: &str,
) -> Result<(), io::Error> {
    if source.is_empty() || !matches!(role, "train" | "held") {
        return Err(invalid("each arrival declares a source identity and train or held role"));
    }
    if roles.get(source).is_some_and(|old| old != role) {
        return Err(invalid("one source identity occurs in both train and held"));
    }
    roles.insert(source.into(), role.into());
    Ok(())
}

/// This is external dataset delivery. It is invoked only after the blind boundary exists; it
/// neither supplies the forward Word's source nor starts another pressure interval.
struct DeliveredPacket {
    packet: Encoded,
    requested: Vec<bool>,
    prefix: bool,
    refusal: Option<RequestRefusal>,
    material_return: bool,
    intake: bool,
}

#[derive(Clone, Copy)]
enum RequestRefusal {
    Shape { what: &'static str, expected: usize, found: usize },
    Unadmitted(&'static str),
}

fn counterpart(
    line: &str,
    source: &str,
    role: &str,
    material_returns: bool,
    ended_at: usize,
    field: &Field,
    entrance: &DrivenEntrance,
    aperture: usize,
) -> Result<DeliveredPacket, Box<dyn Error>> {
    let fields: Vec<&str> = line.split('\t').collect();
    if !matches!(fields.len(), 6 | 7) || fields[0] != (if role == "held" { "score" } else { "text" })
        || fields[1] != source || fields[2] != role
        || fields[3].parse::<usize>()? != ended_at
    {
        return Err(invalid("text counterpart must name its actual pressure pair and ended recording clock").into());
    }
    let labels = fields[4].split(',').map(str::parse).collect::<Result<Vec<usize>, _>>()?;
    // Admit the complete delivered packet before selecting the declared comparison region.
    let packet = entrance.admit(field, &[labels])?.remove(0);
    let packet_length = packet.len();
    let mut refusal = None;
    let compared: Vec<_> = fields[5].split(',').map(|flag| match flag {
        "0" => false, "1" => true, _ => {
            refusal = Some(RequestRefusal::Unadmitted("comparison flags are declared 0 or 1"));
            false
        },
    }).collect();
    let prefix = match fields.get(6).copied() {
        None => false,
        Some("prefix") => {
            if packet_length < aperture {
                refusal = Some(RequestRefusal::Shape {
                    what: "a complete delivered text packet containing the declared comparison prefix",
                    expected: aperture, found: packet_length,
                });
            }
            true
        }
        Some(_) => {
            refusal = Some(RequestRefusal::Unadmitted("the exterior comparison policy is whole or explicit prefix"));
            false
        },
    };
    let expected = if prefix { aperture } else { packet_length };
    if compared.len() != expected {
        refusal = Some(RequestRefusal::Shape { what: "declared flags per actual delivered comparison occurrence",
            expected, found: compared.len() });
    }
    let mut requested = vec![false; packet_length];
    if refusal.is_none() { requested[..expected].copy_from_slice(&compared); }
    Ok(DeliveredPacket { packet, requested, prefix, refusal,
        material_return: material_returns && role == "train", intake: role == "train" })
}

fn answer_region<'f>(
    boundary: &RecordedRegionBoundary<'_, '_>, field: &'f Field,
    delivered: &DeliveredPacket, cursor: &mut PacketPhaseCursor<'f, '_>,
) -> Result<Option<RecordedRegionAnswer<'f>>, HnnError> {
    let receiver = boundary.declaration().receiver();
    let frame = boundary.scope().current();
    let Some(region) = cursor.next_region(field, frame, receiver)? else { return Ok(None) };
    let actual = region.occurrences();
    let mut mask = vec![false; receiver.aperture];
    mask[..actual.len()].copy_from_slice(&delivered.requested[actual.clone()]);
    let selected = mask.iter().filter(|&&flag| flag).count();
    println!("counterpart region at recording clock {}: full packet {} cells; original phase projection {}/{} cells; actual receiver aperture {}; actual Word region {}..{} selected {} stations; request {}; codec fibre dimension {}",
        boundary.scope().end_tick(), delivered.packet.len(), cursor.offset(), delivered.packet.len(),
        receiver.aperture, actual.start, actual.end, selected,
        if delivered.prefix { "explicit partial prefix" } else { "whole packet" },
        delivered.packet.fibre().len());
    if let Some(refusal) = delivered.refusal {
        return Err(match refusal {
            RequestRefusal::Shape { what, expected, found } => HnnError::Shape { what, expected, found },
            RequestRefusal::Unadmitted(reason) => HnnError::Unadmitted { reason },
        });
    }
    if selected == 0 { return Ok(None); }
    region.admit_receiver_frame(field, frame, receiver)?;
    let reading = HolonRatio::compare_region(boundary.boundary().faces()?, &region, &mask)?;
    for (station, phase) in reading.stations().iter().zip(reading.phases()) {
        println!("actual receiving comparison at tick {} station {}: code interval {:?}; phase excess {}; branch {}",
            boundary.scope().station_ticks()[*station], station, phase.code_length, phase.excess, phase.branch);
    }
    println!("actual produced boundary decisions at tick {}: {:?}; material return {}",
        boundary.scope().end_tick(), boundary.boundary().decisions(), delivered.material_return);
    if !delivered.material_return { return Ok(None); }
    boundary.answer(region, mask).map(Some)
}

#[derive(Default)]
struct Responses {
    issued: usize,
    refused: usize,
    landed: usize,
    receiving_moves: usize,
    contact_moves: usize,
}

impl Responses {
    /// Failures after a completed blind point stop further response production, never actual
    /// information intake. A null landed direction or NoScore does not count as material change.
    fn record(&mut self, returned: &ContactCommunication, tick: usize) -> bool {
        let mut stop = false;
        println!("actual native station features at completed recording clock {tick}: {:?}",
            returned.station_features);
        if let Some(error) = returned.observer_refusal.as_ref() {
            self.refused += 1;
            stop = true;
            eprintln!("observer refused after completed native Word at recording clock {tick}: NoScore; {error}");
        }
        for outcome in [&returned.comparison.as_ref().map(|_| ()),
            &returned.held_comparison.as_ref().map(|_| ()),
            &returned.held_publication.as_ref().map(|_| ())] {
            if let Err(error) = outcome {
                self.refused += 1;
                stop = true;
                eprintln!("comparison/publication refused at recording clock {tick}: {error}");
            }
        }
        if let Some(selection) = returned.region.as_ref() {
            println!("actual response coverage: original cells {}..{} of {}; observed {:?}; compared {:?}; native station ticks {:?}",
                selection.occurrences.start, selection.occurrences.end, selection.delivered_extent,
                selection.observed, selection.compared, selection.station_ticks);
        }
        if let Some(publication) = returned.held_publication.as_ref().ok().and_then(|p| p.as_ref()) {
            let contacts_moved = publication.continuation.material.iter().any(|movement|
                movement.factor.entries().iter().any(|x| !x.is_zero()));
            let receiving_moved = publication.receiving.as_ref().is_some_and(|movement| movement.moved());
            if contacts_moved { self.contact_moves += 1; }
            if receiving_moved {
                self.receiving_moves += 1;
                let movement = publication.receiving.as_ref().expect("receiving map moved");
                println!("receiving movement at recording clock {tick}: applied difference {}x{} {:?}; actual reading changes {:?}",
                    movement.difference.rows(), movement.difference.columns(),
                    movement.difference.entries(), movement.reading_changes);
            }
            if contacts_moved || receiving_moved { self.landed += 1; }
        }
        stop
    }
}

fn project_no_score(
    field: &Field, medium: &PhysicalReceiver<'_>, receiver: &ReceiverDeclaration,
    cursor: &mut PacketPhaseCursor<'_, '_>,
) -> Result<(), HnnError> {
    if let Some(region) = cursor.next_region(field, medium.current(), receiver)? {
        let span = region.occurrences();
        println!("NoScore original cells {}..{} of {}: phase projection only, no additional Word or material response",
            span.start, span.end, region.delivered_extent());
    }
    Ok(())
}

/// Actual information intake, called even after a wrong prediction or refused comparison/pub.
/// Each receipt reports its native consumed prefix; there is no automatic aeon close or rekey.
fn intake_packet(
    medium: &mut PhysicalReceiver<'_>, packet: &Encoded, source: &str,
    moment: &mut Option<MomentId>, fetch: NonZeroUsize,
) -> Result<(), Box<dyn Error>> {
    let mut input = PacketInput::new(packet, source.into(), *moment, fetch)?;
    loop {
        let received = match input.ingest_next(medium) {
            Ok(Some(received)) => received,
            Ok(None) => break,
            Err(error) => {
                *moment = input.moment();
                eprintln!("native packet intake refused: actual consumed {} of {}; unconsumed {}; {error}",
                    input.offset(), packet.len(), packet.len()-input.offset());
                return Err(error.into());
            },
        };
        *moment = input.moment();
        println!("native packet intake: actual cells {}..{} requested {}..{} of {}; source lift {:?}->{:?}; recording tick {}->{}; carry_out {}; material comparisons issued 0 by ingress; response {:?}",
            received.span.cells.start, received.span.cells.end, received.span.requested.start,
            received.span.requested.end, packet.len(), received.span.before.lift(), received.span.after.lift(),
            received.span.recording_ticks.start, received.span.recording_ticks.end, received.span.carry_out,
            received.ingress.variation);
        if received.span.carry_out && !input.complete() {
            return Err(invalid(format!("native packet intake incomplete at actual carry-out: consumed {}, unconsumed {}; no source reset or undeclared aeon close", input.offset(), packet.len()-input.offset())).into());
        }
    }
    println!("whole native packet intake {}/{} actual cells; comparison/publication is a separate operation", input.offset(), packet.len());
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 9 {
        return Err(invalid("usage: athena_corpus declaration.tsv arrivals.tsv B_Theta pending_capacity fetch_samples variation_ratios variation_bits variation_column_ticks").into());
    }
    let budget = args[3].parse()?;
    let reference = Reference::new(args[4].parse()?, budget);
    let fetch = NonZeroUsize::new(args[5].parse()?).ok_or_else(|| invalid("fetch_samples is positive"))?;
    let variation = VariationBudget {
        ratios: args[6].parse()?, bits: args[7].parse()?, column_ticks: args[8].parse()?,
    };
    let declaration_path = Path::new(&args[1]);
    let mut declaration = Declaration::read(declaration_path)?;
    let mut response_scope = ResponseScope::read(&mut declaration)?;
    let material_returns = match declaration.0.remove("material_returns").as_deref() {
        None | Some("apply") => true,
        Some("observe") => false,
        _ => return Err(invalid("material_returns is apply or observe; native intake is independent").into()),
    };
    let initial_state = declaration.0.remove("initial_state").map(|path|
        declaration_path.parent().unwrap_or_else(|| Path::new(".")).join(path));
    let (field, theta, recording) = declaration.field(budget)?;
    let current = Current::at_rest(&field);
    let resident = match initial_state.as_ref() {
        Some(path) => {
            // The saved native body is initialization, never an observation fed to comparison.
            // A wrapper or legacy format is refused by the sole existing native decoder.
            let text = std::fs::read_to_string(path)?;
            let state = ContinuingState::from_text(&text)?;
            reference.mount_continued(&field, &current, theta, &state)?
        }
        None => reference.mount_with(&field, &current, theta)?,
    };
    let mut medium = PhysicalReceiver::from_resident(&field, resident)?;
    println!("initialization {}; actual recording clock {}; current lift {:?}; constitution commit {}; prior exposure is externally declared, not inferred from state",
        if initial_state.is_some() { "explicit native whole-state checkpoint" } else { "fresh declared founding" },
        medium.resident().recording().map_or(0, |carry| carry.ticks()), medium.current().lift(),
        medium.constitution().commit());
    let receiver = field.receivers()[0].clone();
    let per_word = medium.declared_contact_steps(&receiver)?;
    if per_word == 0 {
        return Err(invalid("this pressure consumer needs a receiver Word with at least one pressure tick").into());
    }
    let scope = field.ring_word_specialization(medium.constitution(), medium.resident().recording())?;
    scope.admit_composition(PassageComposition::RingWord)?;
    println!("scope RingWord complete-full-tick contact; contacts {:?}; loaded rings {:?}; paired source ports {:?}; receiver aperture {}; pressure ticks per Word {per_word}; B_Theta {budget}; fetch {fetch}; variation {variation:?}",
        scope.contacts(), scope.resonator_rings(), scope.paired_source_ports(), receiver.aperture);
    let entrance = DrivenEntrance::found(
        &field, 1, BoundaryIncidence::declared((1..usize::try_from(field.ring(1).period())?).collect())?,
    )?;
    let empty = entrance.admit(&field, &[Vec::new()])?.remove(0);
    let existing_text: Vec<_> = medium.resident().moments().filter(|moment|
        medium.resident().moment(moment).is_some_and(|source| source.incidence() == [1])).collect();
    if existing_text.len() > 1 {
        return Err(invalid("native initialization contains plural text strands; this exterior declaration needs its actual strand selection").into());
    }
    let mut text_moment = existing_text.first().copied();
    let mut roles = BTreeMap::new();
    let mut paths: BTreeMap<PathBuf, String> = BTreeMap::new();
    let arrivals = Path::new(&args[2]);
    let parent = arrivals.parent().unwrap_or_else(|| Path::new("."));
    let started = Instant::now();
    let (mut pressure_ticks, mut words, mut free_words) = (0usize, 0usize, 0usize);
    let mut responses = Responses::default();
    let mut held_started = false;
    let mut lines = BufReader::new(File::open(arrivals)?).lines().enumerate().peekable();
    while let Some((line_number, line)) = lines.next() {
        let line = line?;
        if line.is_empty() || line.starts_with('#') { continue; }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 4 { return Err(invalid(format!("arrival line {} lacks metadata", line_number + 1)).into()); }
        let (kind, source, role) = (fields[0], fields[1], fields[2]);
        provenance(&mut roles, source, role)?;
        if role == "held" { held_started = true; }
        if held_started && role == "train" {
            return Err(invalid("the training prefix and held arrivals are separated in the supplied order").into());
        }
        let at: usize = fields[3].parse()?;
        let actual = medium.resident().recording().map_or(0, |carry| carry.ticks());
        if at != actual {
            return Err(invalid(format!("arrival line {} recording clock {at} differs from actual {actual}", line_number + 1)).into());
        }
        match kind {
            "pressure" if fields.len() == 7 => {
                let per_word = medium.declared_contact_steps(&receiver)?;
                let path = parent.join(fields[4]).canonicalize()?;
                if paths.get(&path).is_some_and(|old| old != role) {
                    return Err(invalid("one pressure source path occurs in both train and held").into());
                }
                paths.insert(path.clone(), role.into());
                let offset: usize = fields[5].parse()?;
                let count: usize = fields[6].parse()?;
                if count % per_word != 0 {
                    return Err(invalid("pressure arrival ends inside a declared Word; supply its actual full section, no padding or dropping").into());
                }
                let port = Operands::at_cut(&field, medium.constitution(), medium.current())?
                    .resonators()[recording.ring].clone().ok_or_else(|| invalid("the recording port is loaded"))?;
                let mut input = MatchedInput::new(
                    Pcm::open(&path, offset, count, fetch)?, source.into(), recording,
                    port.admittance().clone(), port.hop().clone(), offset, fetch,
                )?;
                if count == 0 {
                    return Err(invalid("a pressure pair must contain an actual full Word before its counterpart").into());
                }
                let ended_at = at.checked_add(count).ok_or_else(|| invalid("recording clock overflows"))?;
                for word in 0..count / per_word {
                    let word_started = Instant::now();
                    response_scope.prepare(&mut medium, variation)?;
                    let last = word + 1 == count / per_word;
                    let begin = medium.resident().held_contact_variation().is_none().then_some(variation);
                    let mut delivery_error = None;
                    let delivered_packet = OnceCell::new();
                    let mut projection = None;
                    let mut delivery_attempted = false;
                    let continuing = input.has_bound_source(&medium);
                    // Only the external event kind is inspected here. The target packet is
                    // admitted inside the post-blind callback and never enters the forward.
                    let observing = last && lines.peek().is_some_and(|(_, line)|
                        line.as_ref().is_ok_and(|line| line.starts_with(
                            if role == "held" { "score\t" } else { "text\t" })));
                    let branch = if observing { "observed" } else { "blind" };
                    let received = if observing {
                        let observe = |boundary: &RecordedRegionBoundary<'_, '_>| {
                            delivery_attempted = true;
                            // Fetch the supplied counterpart only after the actual blind passage.
                            let (_, line) = lines.next().expect("peeked counterpart");
                            let delivered = line.map_err(|error| Box::new(error) as Box<dyn Error>)
                                .and_then(|line| counterpart(&line, source, role, material_returns, ended_at, &field, &entrance, receiver.aperture));
                            match delivered {
                                Ok(delivered) => {
                                    assert!(delivered_packet.set(delivered).is_ok(), "one actual counterpart delivery");
                                    let delivered = delivered_packet.get().expect("counterpart captured after blind end");
                                    projection = Some(PacketPhaseCursor::open(&field, &delivered.packet,
                                        boundary.scope().current(), &receiver)?);
                                    if delivered.material_return && delivered.requested.iter().take(receiver.aperture).any(|&flag| flag) {
                                        responses.issued += 1;
                                    }
                                    answer_region(boundary, &field, delivered, projection.as_mut().unwrap())
                                },
                                Err(error) => { delivery_error = Some(error); Ok(None) },
                            }
                        };
                        if continuing {
                            input.communicate_recorded_contact_region_continuing(&mut medium, &empty, &receiver, observe)
                        } else {
                            input.communicate_recorded_contact_region(&mut medium, &empty, &receiver, begin, observe)
                        }.map(|received| (received.span, Some(received.communication)))
                    } else {
                        if continuing {
                            input.receive_recorded_contact_continuing_blind(&mut medium, &empty, &receiver)
                        } else {
                            input.receive_recorded_contact_blind(&mut medium, &empty, &receiver, begin)
                        }
                            .map(|received| (received.span, None))
                    };
                    let (span, returned) = match received {
                        Ok(received) => received,
                        Err(error) => {
                            eprintln!("pressure passage refused at source sample {}; recording clock {}; comparisons issued {}, refused {}, landed {}; {error}", input.offset(),
                                medium.resident().recording().map_or(0, |carry| carry.ticks()),
                                responses.issued, responses.refused, responses.landed);
                            return Err(error.into());
                        }
                    };
                    words += 1;
                    pressure_ticks += span.samples.len();
                    let j = medium.resident().held_contact_variation().expect("an admitted contact passage carries J").reading();
                    println!("word {words} branch {branch}: elapsed_ns {}; source sample span {}..{}; pressure ticks {}; recording tick span {}..{}; J ratios {} bits {} column_ticks {}; constitution bits {}",
                        word_started.elapsed().as_nanos(), span.samples.start, span.samples.end,
                        span.samples.len(), span.ticks.start, span.ticks.end, j.retained_ratios,
                        j.retained_bits, j.column_ticks, medium.constitution().exact_bits());
                    // Observer/response rejection may skip the callback after a valid completed
                    // blind end. The external packet arrival still occurs at that end and must
                    // not depend on a prediction, numerical score or an issuance being available.
                    if observing && !delivery_attempted {
                        let (_, line) = lines.next().expect("peeked counterpart after completed blind end");
                        match line.map_err(|error| Box::new(error) as Box<dyn Error>)
                            .and_then(|line| counterpart(&line, source, role, material_returns, span.ticks.end, &field, &entrance, receiver.aperture)) {
                            Ok(delivered) => {
                                assert!(delivered_packet.set(delivered).is_ok(), "one actual counterpart delivery");
                                let delivered = delivered_packet.get().unwrap();
                                match PacketPhaseCursor::open(&field, &delivered.packet, medium.current(), &receiver) {
                                    Ok(cursor) => projection = Some(cursor),
                                    Err(error) => eprintln!("counterpart projection refused after completed blind end: {error}; valid information intake remains independent"),
                                }
                            },
                            Err(error) => delivery_error = Some(error),
                        }
                    }
                    if let Some(error) = delivery_error {
                        eprintln!("counterpart delivery refused after admitted pressure span {:?}; {error}", span);
                        return Err(error);
                    }
                    let mut response_stopped = returned.as_ref()
                        .is_some_and(|returned| responses.record(returned, span.ticks.end));
                    // Information intake is a separate lawful operation. A failed score or
                    // material publication above does not decide whether this actual packet enters.
                    if let Some(delivered) = delivered_packet.get() {
                        if let Some(cursor) = projection.as_mut() {
                        let mut projection_admitted = true;
                        if cursor.offset() == 0 {
                            // The completed pressure Word could not issue an observation. It is
                            // not replaced by a cloned station face or a new pressure Word.
                            if let Err(error) = project_no_score(&field, &medium, &receiver, cursor) {
                                projection_admitted = false;
                                eprintln!("NoScore phase projection refused: {error}; actual information intake remains independent");
                            }
                            response_stopped = true;
                        }
                        response_stopped |= delivered.refusal.is_some();
                        while projection_admitted && cursor.offset() < delivered.packet.len() {
                            let next_end = (cursor.offset() + receiver.aperture).min(delivered.packet.len());
                            let requested = delivered.requested[cursor.offset()..next_end].iter().any(|&flag| flag);
                            if delivered.prefix || response_stopped || !requested {
                                if let Err(error) = project_no_score(&field, &medium, &receiver, cursor) {
                                    eprintln!("NoScore phase projection refused: {error}; actual information intake remains independent");
                                    break;
                                }
                                continue;
                            }
                            let started_word = Instant::now();
                            if let Err(error) = response_scope.prepare(&mut medium, variation) {
                                responses.refused += 1;
                                response_stopped = true;
                                eprintln!("response scope preparation refused at actual delivered cells {}..{} after {} ns: {error}; remaining projections NoScore; independent packet intake still attempted", cursor.offset(), next_end, started_word.elapsed().as_nanos());
                                continue;
                            }
                            let previous = cursor.offset();
                            let result = MatchedFreeTermination::communicate_recorded_contact_region(
                                &mut medium, &empty, &receiver, |boundary| {
                                    if delivered.material_return { responses.issued += 1; }
                                    answer_region(boundary, &field, delivered, cursor)
                                });
                            match result {
                                Err(error) => {
                                    responses.refused += 1;
                                    response_stopped = true;
                                    eprintln!("matched free response production refused before complete coverage of cells {previous}..{next_end}: {error}; remaining projections NoScore; actual information intake remains independent");
                                },
                                Ok(received) => {
                                    words += 1;
                                    free_words += 1;
                                    let j = medium.resident().held_contact_variation().unwrap().reading();
                                    println!("word {words} branch free-termination: elapsed_ns {}; actual recording ticks {}..{}; supplied samples none; pressure source ACK unchanged {}; J ratios {} bits {} column_ticks {}; constitution bits {}",
                                        started_word.elapsed().as_nanos(), received.input.ticks.start, received.input.ticks.end,
                                        input.offset(), j.retained_ratios, j.retained_bits, j.column_ticks,
                                        medium.constitution().exact_bits());
                                    response_stopped |= responses.record(&received.communication, received.input.ticks.end);
                                    if cursor.offset() == previous {
                                        if let Err(error) = project_no_score(&field, &medium, &receiver, cursor) {
                                            eprintln!("completed Word's NoScore phase projection refused: {error}; actual information intake remains independent");
                                            break;
                                        }
                                        response_stopped = true;
                                    }
                                },
                            }
                        }
                        } else {
                            eprintln!("actual counterpart has no admitted phase projection: all material response coverage NoScore; information intake remains independent");
                        }
                        if delivered.intake {
                            intake_packet(&mut medium, &delivered.packet, source, &mut text_moment, fetch)?;
                        } else {
                            println!("held score stays exterior: no target cells/source moment/material return entered; reference packet extent declares this supervised free-response horizon");
                        }
                    }
                }
                println!("arrival {} {role} pressure: source samples {offset}..{}, recording ticks {at}..{} at step {}; {words} total full Words, {free_words} free Words; comparisons issued {}, refused {}, landed {}; receiving-map moves {}, contact-factor moves {}; {} ms; constitution commit {} bits {}",
                    line_number + 1, input.offset(), medium.resident().recording().expect("recorded Word published carry").ticks(),
                    field.step(), responses.issued, responses.refused, responses.landed,
                    responses.receiving_moves, responses.contact_moves,
                    started.elapsed().as_millis(), medium.constitution().commit(), medium.constitution().exact_bits());
                if let Some(feedback) = medium.resident().carried().and_then(|c| c.contact_feedback.as_ref()) {
                    println!("actual continuing contact solve fibre at recording clock {}: {:?}; exact bits {}",
                        medium.resident().recording().map_or(0, |r| r.ticks()),
                        feedback.remainders(), feedback.bits());
                }
            }
            "source" if fields.len() == 6 && role == "train"
                && matches!(fields[5], "observed" | "authored" | "inherited") => {
                let labels = fields[4].split(',').map(str::parse).collect::<Result<Vec<usize>, _>>()?;
                let packet = entrance.admit(&field, &[labels])?.remove(0);
                match PacketPhaseCursor::open(&field, &packet, medium.current(), &receiver) {
                    Ok(mut projection) => {
                        while projection.offset() < packet.len() {
                            if let Err(error) = project_no_score(&field, &medium, &receiver, &mut projection) {
                                eprintln!("standalone NoScore projection refused: {error}; information intake remains independent");
                                break;
                            }
                        }
                        println!("standalone source {}: {} actual delivered cells; {} NoScore phase projections; material comparisons issued 0; no semantic-truth privilege", fields[5], packet.len(), projection.offset());
                    }
                    Err(error) => eprintln!("standalone phase projection refused: {error}; material comparisons issued 0; information intake remains independent"),
                }
                intake_packet(&mut medium, &packet, source, &mut text_moment, fetch)?;
            }
            _ => return Err(invalid("arrival is a pressure pair or declared unscored source; text follows its own blind end; held targets do not enter the medium").into()),
        }
    }
    println!("intake complete: {pressure_ticks} supplied pressure ticks, {words} declared full Words including {free_words} free-termination Words; material comparisons issued {}, refused {}, landed {}; receiving-map moves {}, contact-factor moves {}; constitution commit {}; state bits {}; {} ms",
        responses.issued, responses.refused, responses.landed, responses.receiving_moves, responses.contact_moves,
        medium.constitution().commit(), medium.resident().state_bits(), started.elapsed().as_millis());
    let final_response = medium.resident().held_contact_variation().map(|held| held.reading());
    println!("campaign response work: ended {} plus current {}; ended operator basis images {} plus current {}; full wall_ns {} including prospective origin/finite installation",
        response_scope.ended_column_ticks, final_response.map_or(0, |r| r.column_ticks),
        response_scope.ended_basis_images, final_response.map_or(0, |r| r.operator_basis_evaluations),
        started.elapsed().as_nanos());
    Ok(())
}

#[cfg(test)]
mod scope_tests {
    use super::*;
    use holonics::hnn::ConstitutionRead;
    use holonics::ratio::{integer, rat};

    /// The private apparatus declaration and PCM remain external. This regression deliberately
    /// executes the example's real boundary owners and the public library consumer, rather than
    /// replacing PCM, founding material, source intake or the native comparison with a fixture.
    /// Run explicitly with `cargo test --example athena_corpus --release public_pcm_causal_chain
    /// -- --ignored --nocapture`; the three HOLONICS_CAUSAL_* paths and PARAMETERS are supplied
    /// by the source-bound private harness. No payload or private path belongs in this source.
    #[test]
    #[ignore = "requires the declared private PCM/declaration/arrival apparatus"]
    fn public_pcm_causal_chain_retains_a_receiving_change_in_a_later_blind_read() {
        let declaration_path=PathBuf::from(std::env::var("HOLONICS_CAUSAL_DECLARATION").unwrap());
        let arrivals=PathBuf::from(std::env::var("HOLONICS_CAUSAL_ARRIVALS").unwrap());
        let zero_arrivals=PathBuf::from(std::env::var("HOLONICS_CAUSAL_ZERO_ARRIVALS").unwrap());
        let arguments=std::env::var("HOLONICS_CAUSAL_PARAMETERS").unwrap()
            .split(',').map(str::parse::<u64>).collect::<Result<Vec<_>,_>>().unwrap();
        assert_eq!(arguments.len(),6);
        let (budget,pending,fetch)=(arguments[0],usize::try_from(arguments[1]).unwrap(),
            NonZeroUsize::new(usize::try_from(arguments[2]).unwrap()).unwrap());
        let variation=VariationBudget { ratios:usize::try_from(arguments[3]).unwrap(),
            bits:arguments[4],column_ticks:usize::try_from(arguments[5]).unwrap() };

        let run=|manifest:&Path,apply:bool| {
            let mut declaration=Declaration::read(&declaration_path).unwrap();
            let mut response_scope=ResponseScope::read(&mut declaration).unwrap();
            assert!(response_scope.finite.is_none(),"this control uses the declared exact codec");
            declaration.0.remove("material_returns");
            assert!(declaration.0.remove("initial_state").is_none(),"the matched founding is fresh");
            let (field,theta,recording)=declaration.field(budget).unwrap();
            let current=Current::at_rest(&field);
            let receiver=field.receivers()[0].clone();
            let reference=Reference::new(pending,budget);
            let resident=reference.mount_with(&field,&current,theta.clone()).unwrap();
            let mut medium=PhysicalReceiver::from_resident(&field,resident).unwrap();
            let entrance=DrivenEntrance::found(&field,1,BoundaryIncidence::declared(
                (1..usize::try_from(field.ring(1).period()).unwrap()).collect()).unwrap()).unwrap();
            let empty=entrance.admit(&field,&[Vec::new()]).unwrap().remove(0);
            let lines=BufReader::new(File::open(manifest).unwrap()).lines()
                .map(Result::unwrap).filter(|line|!line.is_empty()&&!line.starts_with('#'))
                .take(3).collect::<Vec<_>>();
            assert_eq!(lines.len(),3,"two complete real pressure arrivals surround the first packet");
            let parent=manifest.parent().unwrap();
            let initial_map=theta.receiving_map(receiver.ring).unwrap().clone();
            let mut text_moment=None;
            let mut first=None;
            let mut later=None;
            let mut first_intake=None;
            for (stage,line_index) in [0,2].into_iter().enumerate() {
                let fields=lines[line_index].split('\t').collect::<Vec<_>>();
                assert_eq!(fields.len(),7);
                assert_eq!((fields[0],fields[2]),("pressure","train"));
                let at=fields[3].parse::<usize>().unwrap();
                assert_eq!(at,medium.resident().recording().map_or(0,|carry|carry.ticks()));
                let count=fields[6].parse::<usize>().unwrap();
                let offset=fields[5].parse::<usize>().unwrap();
                let steps=medium.declared_contact_steps(&receiver).unwrap();
                assert!(count>steps&&count%steps==0);
                let ops=Operands::at_cut(&field,medium.constitution(),medium.current()).unwrap();
                let port=ops.resonators()[recording.ring].as_ref().unwrap();
                let mut input=MatchedInput::new(Pcm::open(&parent.join(fields[4]),offset,count,fetch).unwrap(),
                    fields[1].into(),recording,port.admittance().clone(),port.hop().clone(),offset,fetch).unwrap();
                for section in 0..count/steps {
                    response_scope.prepare(&mut medium,variation).unwrap();
                    let last=section+1==count/steps;
                    let continuing=input.has_bound_source(&medium);
                    let begin=medium.resident().held_contact_variation().is_none().then_some(variation);
                    if !last {
                        let received=if continuing {
                            input.receive_recorded_contact_continuing_blind(&mut medium,&empty,&receiver)
                        } else {
                            input.receive_recorded_contact_blind(&mut medium,&empty,&receiver,begin)
                        }.unwrap();
                        assert!(received.reception.closes());
                        continue;
                    }
                    let delivered=OnceCell::new();
                    let mut cursor=None;
                    let observe=|boundary:&RecordedRegionBoundary<'_, '_>| {
                        if stage==1 { return Ok(None); }
                        let packet=counterpart(&lines[1],fields[1],"train",apply,
                            at+count,&field,&entrance,receiver.aperture).unwrap();
                        assert!(packet.prefix&&packet.intake&&packet.refusal.is_none());
                        assert!(delivered.set(packet).is_ok());
                        let packet=delivered.get().unwrap();
                        cursor=Some(PacketPhaseCursor::open(&field,&packet.packet,
                            boundary.scope().current(),&receiver)?);
                        answer_region(boundary,&field,packet,cursor.as_mut().unwrap())
                    };
                    let received=if continuing {
                        input.communicate_recorded_contact_region_continuing(&mut medium,&empty,&receiver,observe)
                    } else {
                        input.communicate_recorded_contact_region(&mut medium,&empty,&receiver,begin,observe)
                    }.unwrap();
                    assert!(received.communication.closes());
                    assert_eq!(received.span.ticks.end,at+count);
                    assert!(received.communication.observer_refusal.is_none());
                    assert!(received.communication.held_publication.is_ok());
                    for point in received.communication.boundary.readings() {
                        assert_eq!(point.tick,at+count-steps+point.crossing,
                            "the actual compared/read station belongs to this last native Word, before its completed boundary");
                    }
                    if stage==0 {
                        let packet=delivered.get().expect("first packet delivered only after the blind Word");
                        let cursor=cursor.as_mut().unwrap();
                        while cursor.offset()<packet.packet.len() {
                            project_no_score(&field,&medium,&receiver,cursor).unwrap();
                        }
                        let before=medium.resident().recording().unwrap().clone();
                        intake_packet(&mut medium,&packet.packet,fields[1],&mut text_moment,fetch).unwrap();
                        assert_eq!(medium.resident().recording(),Some(&before));
                        let source=medium.resident().moment(&text_moment.unwrap()).unwrap();
                        assert_eq!(source.cells(),packet.packet.len() as u64);
                        assert_eq!(source.incidence(),[1],"the returned own handle resolves the actual text source");
                        // Compare the actual source/current/primal future after common whole intake;
                        // the receiving material and differential scope are read separately.
                        first_intake=Some((medium.current().clone(),medium.resident().address().clone(),
                            medium.resident().carried().unwrap().clone(),before,source.clone(),packet.packet.clone()));
                        first=Some((received.communication,medium.constitution().clone()));
                    } else {
                        assert!(received.communication.held_comparison.as_ref().unwrap().is_none());
                        assert!(received.communication.held_publication.as_ref().unwrap().is_none());
                        later=Some(received.communication);
                    }
                }
                assert_eq!(input.offset(),offset+count,"ACK follows each actual native publication");
            }
            (initial_map,first.unwrap(),first_intake.unwrap(),later.unwrap(),
                medium.resident().carried().unwrap().clone(),medium.resident().recording().unwrap().clone())
        };
        let apply=run(&arrivals,true);
        let observe=run(&arrivals,false);
        let zero=run(&zero_arrivals,true);
        assert_eq!(apply.0,observe.0);
        assert!(apply.0.entries().iter().all(Zero::is_zero));
        assert_eq!(apply.1.0.station_features,observe.1.0.station_features);
        assert!(apply.1.0.station_features.iter().flatten().any(|x|!x.is_zero()));
        assert!(zero.1.0.station_features.iter().flatten().all(Zero::is_zero));
        assert_eq!(apply.1.0.boundary,observe.1.0.boundary,
            "the first produced read precedes both the returned material and independent teacher intake");
        let publication=apply.1.0.held_publication.as_ref().unwrap().as_ref().unwrap();
        let own_scope=publication.contact_candidate_scope.expect("this actual cut returns its declared conditional scope");
        assert_eq!(publication.publication.contact_candidate_scope,Some(own_scope));
        for (_,step) in &publication.publication.steps {
            assert_eq!(step.contact_candidate_scope,Some(own_scope));
        }
        assert!(publication.receiving.as_ref().unwrap().moved());
        let moved=publication.receiving.as_ref().unwrap();
        assert_eq!(&moved.before,&apply.0);
        assert_eq!(apply.1.1.receiving_map(moved.receiver),Some(&moved.after));
        assert!(publication.continuation.material.iter().all(|m|m.factor.entries().iter().all(Zero::is_zero)));
        assert_ne!(apply.1.1.receiving_map(2),Some(&apply.0));
        assert_eq!(observe.1.1.receiving_map(2),Some(&observe.0));
        assert_eq!(zero.1.1.receiving_map(2),Some(&zero.0));
        assert_eq!(apply.2,observe.2,"same pressure and whole teacher intake preserve the same actual primal/source future");
        assert_eq!(apply.2.4,zero.2.4);
        assert_eq!(apply.2.5,zero.2.5,"pressure interventions receive the same complete real target packet");
        assert_eq!(apply.3.station_features,observe.3.station_features);
        assert_eq!(apply.4,observe.4);
        assert_eq!(apply.5,observe.5);
        let actual=apply.3.boundary.readings();
        let control=observe.3.boundary.readings();
        assert_eq!(actual.len(),control.len());
        assert!(actual.iter().zip(control).all(|(a,b)|
            (a.station,a.crossing,a.tick)==(b.station,b.crossing,b.tick)));
        assert!(actual.iter().zip(control).any(|(a,b)|a.read.logits!=b.read.logits),
            "the later actual blind StationRead consumes the retained native receiving-map change");
        assert!(control.iter().flat_map(|s|&s.read.logits).all(Zero::is_zero));
        println!("public PCM causal chain PASS: first pressure support before teacher, actual receiving publication, identical whole teacher/primal/clocks, and separating later actual blind logits; no emitted-class or useful-transcription grade");
    }

    #[test]
    fn exterior_region_reader_equals_its_native_comparison_at_sparse_tail_and_winding() {
        let (field, theta, recording) = field_fixture();
        let receiver = field.receivers()[0].clone();
        let entrance = DrivenEntrance::found(&field,1,
            BoundaryIncidence::declared(vec![1]).unwrap()).unwrap();
        let packet = entrance.admit(&field,&[vec![0,0,0]]).unwrap().remove(0);
        let empty = packet.part(0..0).unwrap();
        // Independently mounted actual producers at two declared windings. This is a reader
        // parity witness in each native frame, not a claim about an unimplemented rechart.
        for winding in [0,3] {
            let current = Current::at(&field,vec![BigInt::from(0),BigInt::from(0),
                BigInt::from(winding*field.ring(receiver.ring).period())]).unwrap();
            let reference = Reference::new(4,u64::MAX);
            let resident = reference.mount_with(&field,&current,theta.clone()).unwrap();
            let mut medium = PhysicalReceiver::from_resident(&field,resident).unwrap();
            let steps = medium.declared_contact_steps(&receiver).unwrap();
            let ops = Operands::at_cut(&field,&theta,&current).unwrap();
            let shape = holonics::hnn::word::EndChange::rest(&field,&ops);
            let states = shape.storage.iter().flatten().count()
                +shape.arrivals.iter().flatten().flatten().count()
                +shape.states.iter().flatten().flatten().count()
                +shape.resonators.iter().flatten().flatten().flatten().count();
            let parameters:usize=(0..field.contacts().len()).map(|a|
                [theta.contact_storage(a),theta.contact_stiffness(a),theta.contact_dissipation(a)]
                    .iter().map(|m|m.rows()*m.columns()).sum::<usize>()).sum();
            let budget = VariationBudget {
                ratios:(6*parameters*states+states+parameters+1)
                    .max(receiver.aperture*2*field.alphabet()*(2*parameters+states)),
                bits:u64::MAX,column_ticks:4*steps*(states+parameters),
            };
            let wave = holonics::hnn::wave::MatchedWave::new(integer(2),field.step().clone(),
                (0..3*steps).map(|n|rat((n as i64%5)+1,7)).collect()).unwrap();
            medium.receive_recorded_contact_blind(&empty,&receiver,&wave,0,
                Some(recording),Some(budget)).unwrap();
            let mut cursor = PacketPhaseCursor::open(&field,&packet,medium.current(),&receiver).unwrap();
            for section in 0..2 {
                let mut exterior = None;
                let received = medium.communicate_recorded_contact_region_continuing(
                    &empty,&receiver,&wave,(section+1)*steps,|boundary| {
                        let region = cursor.next_region(&field,boundary.scope().current(),
                            &receiver)?.unwrap();
                        let mask = region.observations().iter().map(Option::is_some).collect::<Vec<_>>();
                        if section==1 {
                            assert_eq!(mask,vec![true,false]);
                            assert_eq!(region.occurrences(),2..3);
                        }
                        let faces = boundary.boundary().faces()?;
                        let ratio = HolonRatio::compare_region(faces.clone(),&region,&mask)?;
                        assert_eq!(boundary.boundary().first_station(),0);
                        exterior = Some((faces,ratio));
                        boundary.answer(region,mask).map(Some)
                    }).unwrap();
                let (faces,ratio) = exterior.unwrap();
                let credit = received.held_comparison.as_ref().unwrap().as_ref().unwrap();
                assert_eq!(credit.ratio.faces(),&faces);
                assert_eq!(&credit.ratio,&ratio);
                assert_eq!(credit.ratio.stations(),ratio.stations());
                assert_eq!(credit.ratio.phases(),ratio.phases());
                assert_eq!(credit.ratio.code_length().unwrap(),ratio.code_length().unwrap());
                assert_eq!(credit.ratio.covector().unwrap(),ratio.covector().unwrap());
                assert_eq!(received.blind_recording.as_ref().unwrap().ticks(),(section+2)*steps);
            }
            assert_eq!(cursor.offset(),packet.len());
        }
    }

    fn field_fixture() -> (Field, Constitution, RecordingDeclaration) {
        let values = [
            ("audio_period","2"),("text_period","2"),("receiver_period","7"),
            ("audio_admittance","2"),("text_admittance","2"),("receiver_admittance","2"),
            ("contact_admittance","2"),("audio_exponent","0"),("text_exponent","0"),
            ("step","1"),("audio_capacity","1"),("audio_stiffness","1"),("audio_dissipation","0"),
            ("recording_lattice","32"),("aperture","2"),("tolerance","1/16"),
            ("context_depth","2"),("prior_mass","1"),("receiving_prior","0"),
            ("crib_window","16"),("crib_offset","1"),("population","65536"),("exponent_grain","1"),
        ].into_iter().map(|(k,v)| (k.to_owned(),v.to_owned())).collect();
        Declaration(values).field(u64::MAX).unwrap()
    }

    #[test]
    fn delivered_suffix_policy_refusal_keeps_whole_independent_native_information_intake() {
        let (field, theta, recording) = field_fixture();
        let receiver = field.receivers()[0].clone();
        let current = Current::at_rest(&field);
        let reference = Reference::new(4,u64::MAX);
        let resident = reference.mount_with(&field,&current,theta.clone()).unwrap();
        let mut medium = PhysicalReceiver::from_resident(&field,resident).unwrap();
        let steps = medium.declared_contact_steps(&receiver).unwrap();
        let ops = Operands::at_cut(&field,&theta,&current).unwrap();
        let shape = holonics::hnn::word::EndChange::rest(&field,&ops);
        let states = shape.storage.iter().flatten().count()+shape.arrivals.iter().flatten().flatten().count()
            +shape.states.iter().flatten().flatten().count()+shape.resonators.iter().flatten().flatten().flatten().count();
        let parameters:usize=(0..field.contacts().len()).map(|a|
            [theta.contact_storage(a),theta.contact_stiffness(a),theta.contact_dissipation(a)]
                .iter().map(|m|m.rows()*m.columns()).sum::<usize>()).sum();
        let budget = VariationBudget { ratios:(6*parameters*states+states+parameters+1)
            .max(receiver.aperture*2*field.alphabet()*(2*parameters+states)),
            bits:u64::MAX,column_ticks:4*steps*(states+parameters) };
        let entrance = DrivenEntrance::found(&field,1,BoundaryIncidence::declared(vec![1]).unwrap()).unwrap();
        let packet = entrance.admit(&field,&[vec![0,0,0,0,0]]).unwrap().remove(0);
        let empty = packet.part(0..0).unwrap();
        let wave = holonics::hnn::wave::MatchedWave::new(integer(2),field.step().clone(),
            (0..2*steps).map(|n|rat((n as i64%3)+1,7)).collect()).unwrap();
        medium.receive_recorded_contact_blind(&empty,&receiver,&wave,0,Some(recording),Some(budget)).unwrap();
        let delivered = DeliveredPacket { packet:packet.clone(),requested:vec![true;packet.len()],
            prefix:false,refusal:None,material_return:true,intake:true };
        let mut cursor = PacketPhaseCursor::open(&field,&delivered.packet,medium.current(),&receiver).unwrap();
        medium.communicate_recorded_contact_region_continuing(&empty,&receiver,&wave,steps,
            |boundary| answer_region(boundary,&field,&delivered,&mut cursor)).unwrap();
        assert_eq!(cursor.offset(),receiver.aperture);
        assert!(cursor.offset()<packet.len(), "a real suffix remains after the first native response");
        let physical = medium.resident().carried().unwrap().clone();
        let port = medium.resident().recording().unwrap().clone();
        let material = medium.constitution().clone();
        let old = medium.resident().held_contact_variation().unwrap().clone();
        let mut policy = ResponseScope { words:None,finite:Some((integer(1),
            Rat::new(BigInt::from(1),BigInt::from(1)<<1024))),installed:false,
            ended_column_ticks:0,ended_basis_images:0 };
        assert!(policy.prepare(&mut medium,budget).is_err(),
            "the predeclared error box genuinely excludes the canonical codec defect");
        assert!(!policy.installed);
        assert_eq!(medium.resident().carried(),Some(&physical));
        assert_eq!(medium.resident().recording(),Some(&port));
        assert_eq!(medium.constitution(),&material);
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(),old.columns());
        assert_eq!(medium.resident().held_contact_variation().unwrap().column_radii(),old.column_radii());
        while cursor.offset()<packet.len() {
            project_no_score(&field,&medium,&receiver,&mut cursor).unwrap();
        }
        let mut moment=None;
        intake_packet(&mut medium,&packet,"actual-delivered-counterpart",&mut moment,
            NonZeroUsize::new(1).unwrap()).unwrap();
        assert_eq!(medium.resident().moment(&moment.unwrap()).unwrap().cells(),packet.len() as u64);
        assert_eq!(medium.resident().recording(),Some(&port));
        assert_eq!(medium.constitution(),&material);
    }
}
