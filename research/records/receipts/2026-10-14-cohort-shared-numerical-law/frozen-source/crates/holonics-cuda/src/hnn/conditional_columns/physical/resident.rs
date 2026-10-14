//! Reusable numerical laws and their resident realization. Mutable ingress is
//! addressed separately from constants; native issuance stays per execution.
use super::*;
use crate::cuda::GraphExec;
use crate::hnn::card::CardBuffer;
use holonics::hnn::word::realization::{SectionDrive, SectionRemainders};
use holonics::hnn::word::variation::{ContactCoordinate, SectionOperatorFamily};
use holonics::hnn::word::{EndChange, RecordingInputKind};
use holonics::hnn::{Field, propagation::Operands, ring::ResonatorOperands};
use std::cell::Cell;

pub(super) const INPUTS: &str = "hnn_physical_inputs";

#[derive(Clone, Debug)]
pub(super) enum Ingress {
    Point(u8, usize, usize, usize),
    Fibre(u8, usize, usize, usize),
    LoadedRemainder(usize, usize, usize),
    Center(usize, usize),
    Radius(usize, usize),
    Pressure(usize),
}
impl Ingress {
    pub(super) fn read<'a>(&self, p: &'a PhysicalSectionPacket<'_>) -> Result<&'a Rat, HnnError> {
        let value = match *self {
            Self::Point(k, r, s, i) => match k {
                0 => p.opening().storage.get(r).and_then(|v| v.get(i)),
                1 => p
                    .opening()
                    .arrivals
                    .get(r)
                    .and_then(|v| v.get(s))
                    .and_then(|v| v.get(i)),
                2 => p
                    .opening()
                    .states
                    .get(r)
                    .and_then(|v| v.get(s))
                    .and_then(|v| v.get(i)),
                3 => p
                    .opening()
                    .resonators
                    .get(r)
                    .and_then(Option::as_ref)
                    .and_then(|v| v.get(s))
                    .and_then(|v| v.get(i)),
                _ => None,
            },
            Self::Fibre(k, r, s, i) => {
                let f = p.remainders();
                match k {
                    0 => f.anchors.get(r).and_then(|v| v.get(i)),
                    1 => f.storage.get(r).and_then(|v| v.get(i)),
                    2 => f.element_drive.get(r).and_then(|v| v.get(i)),
                    3 => f.solves.get(r).and_then(|v| v.get(i)),
                    4 => f
                        .arrivals
                        .get(r)
                        .and_then(|v| v.get(s))
                        .and_then(|v| v.get(i)),
                    5 => f
                        .states
                        .get(r)
                        .and_then(|v| v.get(s))
                        .and_then(|v| v.get(i)),
                    _ => None,
                }
            }
            Self::LoadedRemainder(r, k, i) => p
                .resonators()
                .get(r)
                .and_then(Option::as_ref)
                .and_then(|v| match k {
                    0 => v.remainders.rate.get(i),
                    1 => v.remainders.state[0].get(i),
                    2 => v.remainders.state[1].get(i),
                    _ => None,
                }),
            Self::Center(r, i) => p.panel().centers().get(r).and_then(|v| v.get(i)),
            Self::Radius(r, i) => p.panel().radii().get(r).and_then(|v| v.get(i)),
            Self::Pressure(t) => match p.drive() {
                SectionDrive::Supplied(v) => v.get(t),
                SectionDrive::FreeTermination => None,
            },
        };
        value.ok_or(HnnError::Unadmitted {
            reason: "mutable ingress fits its actual native numerical law",
        })
    }
}
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(super) struct WireIngress {
    pub slot: u32,
    pub value: WireRatio,
}

type Shape = (
    Vec<usize>,
    Vec<[usize; 2]>,
    Vec<[usize; 2]>,
    Vec<Option<[usize; 2]>>,
    Vec<Option<usize>>,
);
fn shape(p: &EndChange) -> Shape {
    (
        p.storage.iter().map(Vec::len).collect(),
        p.arrivals
            .iter()
            .map(|v| [v[0].len(), v[1].len()])
            .collect(),
        p.states.iter().map(|v| [v[0].len(), v[1].len()]).collect(),
        p.resonators
            .iter()
            .map(|v| v.as_ref().map(|v| [v[0].len(), v[1].len()]))
            .collect(),
        p.resonator_phases.clone(),
    )
}
type FibreShape = (Vec<Vec<usize>>, Vec<[usize; 2]>, Vec<[usize; 2]>, bool);
fn fibre_shape(f: &SectionRemainders) -> FibreShape {
    (
        [&f.anchors, &f.storage, &f.element_drive, &f.solves]
            .iter()
            .map(|r| r.iter().map(Vec::len).collect())
            .collect(),
        f.arrivals
            .iter()
            .map(|v| [v[0].len(), v[1].len()])
            .collect(),
        f.states.iter().map(|v| [v[0].len(), v[1].len()]).collect(),
        f.solves_continuing,
    )
}
/// Full numerical equality, not a clock/hash/pointer standing in for a native owner.
#[derive(PartialEq, Eq)]
pub(super) struct Descriptor {
    action: holonics::hnn::word::variation::ContactVariationAction,
    linearization: holonics::hnn::word::variation::ContactLinearization,
    field: Field,
    operands: Operands,
    shape: Shape,
    fibres: FibreShape,
    loaded_remainders: Vec<Option<[usize; 3]>>,
    phase_schedule: Vec<[Vec<Option<usize>>; 2]>,
    directions: Vec<ContactCoordinate>,
    forms: Vec<[ExactRatMatrix; 3]>,
    operators: std::sync::Arc<SectionOperatorFamily>,
    units: Vec<Rat>,
    center_meshes: Vec<Vec<Rat>>,
    radius_meshes: Vec<Vec<Rat>>,
    envelopes: Vec<Vec<Rat>>,
    recording: ResonatorOperands,
    recording_lattice: Option<holonics::hnn::constitution::Lattice>,
    ring: usize,
    coordinate: usize,
    ticks: usize,
    kind: RecordingInputKind,
    station: Option<station::SamplingLayout>,
}
impl Descriptor {
    pub(super) fn of(p: &PhysicalSectionPacket<'_>) -> Result<Self, HnnError> {
        let mut phase_schedule = Vec::new();
        for t in 0..p.ticks() {
            let at = p
                .opened_at()
                .checked_add(t)
                .ok_or(HnnError::CountOverflow)?;
            phase_schedule.push(std::array::from_fn(|side| {
                let clock = if side == 0 { at.saturating_sub(1) } else { at };
                p.operands()
                    .resonators()
                    .iter()
                    .map(|r| r.as_ref().map(|r| r.phase_at(clock)))
                    .collect()
            }));
        }
        Ok(Self {
            action: p.panel().action(),
            linearization: p.panel().linearization(),
            field: p.field().clone(),
            operands: p.operands().clone(),
            shape: shape(p.opening()),
            fibres: fibre_shape(p.remainders()),
            loaded_remainders: p
                .resonators()
                .iter()
                .map(|r| {
                    r.as_ref().map(|r| {
                        [
                            r.remainders.rate.len(),
                            r.remainders.state[0].len(),
                            r.remainders.state[1].len(),
                        ]
                    })
                })
                .collect(),
            phase_schedule,
            directions: p.panel().directions().to_vec(),
            forms: p.panel().forms().to_vec(),
            operators: std::sync::Arc::clone(p.panel().operator_family()),
            units: p.panel().raw_basis_units().to_vec(),
            center_meshes: p.panel().center_meshes().to_vec(),
            radius_meshes: p.panel().radius_meshes().to_vec(),
            envelopes: p.panel().envelopes().to_vec(),
            recording: p.recording().operands().clone(),
            recording_lattice: p.recording().lattice(),
            ring: p.recording().ring(),
            coordinate: p.recording().coordinate(),
            ticks: p.ticks(),
            kind: p.drive().kind(),
            station: station::SamplingLayout::of(p)?,
        })
    }
}
pub(super) fn slot(p: &PhysicalSectionPacket<'_>) -> usize {
    match p.drive() {
        SectionDrive::Supplied(_) => 0,
        SectionDrive::FreeTermination => 1,
    }
}

pub(super) struct ResidentLaw<'c> {
    pub descriptor: Descriptor,
    // These three numerical owners are immutable after clear_ingress. Equal
    // descriptors may share them; no private issuance, mutable input or card
    // allocation enters these references.
    pub section: Rc<law::Section>,
    pub outputs: Rc<Vec<Scalar>>,
    pub program: Rc<LoweredArithmetic>,
    pub resident: Option<ResidentArithmetic<'c>>,
    pub descriptor_bits: u64,
}
impl<'c> ResidentLaw<'c> {
    /// Compile only a new complete numerical descriptor. Shared owners contain
    /// neither the native occurrence's key nor any unsanitized flowing input.
    pub(super) fn compiled_or_reused<'a>(
        packet: &PhysicalSectionPacket<'_>,
        descriptor: Descriptor,
        candidates: impl Iterator<Item = &'a Self>,
        stats: &mut StageAccounting,
    ) -> Result<Self, HnnError>
    where
        'c: 'a,
    {
        if let Some(peer) = candidates.into_iter().find(|p| p.descriptor == descriptor) {
            stats.law_reuses += 1;
            stats.shared_law_reuses += 1;
            return Ok(Self {
                descriptor,
                section: Rc::clone(&peer.section),
                outputs: Rc::clone(&peer.outputs),
                program: Rc::clone(&peer.program),
                resident: None,
                descriptor_bits: packet.stored_bits()?,
            });
        }
        let stamp = Instant::now();
        let section = law::Section::compile(packet)?;
        stats.compile_ns += stamp.elapsed().as_nanos();
        let stamp = Instant::now();
        let outputs = section.outputs();
        let program = section.lower(&outputs)?;
        section.clear_ingress();
        stats.lower_ns += stamp.elapsed().as_nanos();
        stats.compilations += 1;
        Ok(Self {
            descriptor,
            section: Rc::new(section),
            outputs: Rc::new(outputs),
            program: Rc::new(program),
            resident: None,
            descriptor_bits: packet.stored_bits()?,
        })
    }
    pub(super) fn stored_bits(&self, card: &Card) -> Result<u64, HnnError> {
        // Deliberately charge a full numerical owner for every retained view,
        // even when Rc shares it. Device buffers/ingress remain independently
        // charged. Sharing never weakens this existing before-motion bound.
        let inputs = self
            .program
            .inputs
            .len()
            .max(1)
            .checked_mul(core::mem::size_of::<WireIngress>())
            .ok_or(HnnError::CountOverflow)?;
        let reset = self
            .program
            .initial
            .len()
            .checked_mul(core::mem::size_of::<WireRatio>())
            .ok_or(HnnError::CountOverflow)?;
        let bytes = self
            .program
            .bytes()?
            .checked_add(u64::try_from(inputs + reset).map_err(|_| HnnError::CountOverflow)?)
            .ok_or(HnnError::CountOverflow)?;
        let local = self
            .program
            .kernel_workspace(card)
            .map_err(|_| HnnError::Unadmitted {
                reason: "resident numerical law fits actual lowered workspace",
            })?
            .0;
        bytes
            .checked_mul(3)
            .and_then(|b| b.checked_add(local))
            .and_then(|b| b.checked_mul(8))
            .and_then(|b| b.checked_add(self.program.host_bits))
            .and_then(|b| b.checked_add(self.descriptor_bits))
            .and_then(|b| {
                b.checked_add(
                    (core::mem::size_of::<Self>()
                        + core::mem::size_of::<law::Section>()
                        + core::mem::size_of::<Vec<Scalar>>()
                        + core::mem::size_of::<LoweredArithmetic>()
                        // Three Rc allocations, each with strong and weak counts.
                        + 3 * 2 * core::mem::size_of::<usize>()
                        + self.program.inputs.len() * core::mem::size_of::<(u32, Ingress)>())
                        as u64
                        * 8,
                )
            })
            .ok_or(HnnError::CountOverflow)
    }
}

/// Buffers outlive the captured graph and every submitted use. Reset and ingress
/// precede the first arithmetic level on the same stream at every execution.
pub(super) struct ResidentArithmetic<'c> {
    graph: GraphExec,
    _initial: CardBuffer<'c, WireRatio>,
    _values: CardBuffer<'c, WireRatio>,
    _ops: CardBuffer<'c, WireOperation>,
    _indices: CardBuffer<'c, WireResult>,
    selected: CardBuffer<'c, WireRatio>,
    status: CardBuffer<'c, u32>,
    ingress: CardBuffer<'c, WireIngress>,
    input_count: usize,
    available: Cell<bool>,
}
fn layout(card: &Card, entry: &EntryCensus, cells: usize) -> Result<Layout, DeviceError> {
    let threads = card
        .census()
        .warp
        .min(entry.max_threads_per_block)
        .min(card.census().max_threads_per_block);
    let cells = u32::try_from(cells).map_err(|_| DeviceError::Launch {
        entry: entry.name,
        clause: "physical cell count fits",
    })?;
    if threads == 0 || cells == 0 || cells.div_ceil(threads) > card.census().max_grid.x {
        return Err(DeviceError::Launch {
            entry: entry.name,
            clause: "physical grid fits actual census",
        });
    }
    Ok(Layout {
        grid: Dim3::x(cells.div_ceil(threads)),
        block: Dim3::x(threads),
        shared: 0,
        realization: Realization::ArithmeticCells {
            cells: u64::from(cells),
            threads,
        },
    })
}
impl<'c> ResidentArithmetic<'c> {
    pub(super) fn new(
        card: &'c Card,
        p: &LoweredArithmetic,
        stats: &mut StageAccounting,
    ) -> Result<Self, SectionError> {
        let stamp = Instant::now();
        let initial = card.upload(&p.initial)?;
        let values = card.alloc::<WireRatio>(p.initial.len())?;
        let ops = card.upload(&p.operations)?;
        let indices = card.upload(&p.result)?;
        let selected = card.alloc::<WireRatio>(p.result.len())?;
        let status = card.upload(&vec![0u32; p.regions * 2])?;
        let ingress = card.alloc::<WireIngress>(p.inputs.len().max(1))?;
        stats.allocate_upload_ns += stamp.elapsed().as_nanos();
        let entry = card.entry(ENTRY)?;
        let result_entry = card.entry(RESULTS)?;
        let input_entry = card.entry(INPUTS)?;
        let stamp = Instant::now();
        let graph = card.capture(|| {
            card.copy_within(&initial, 0, &values, 0, initial.len())?;
            card.zero_octets(&status, 0, p.regions * 2 * core::mem::size_of::<u32>())?;
            if !p.inputs.is_empty() {
                let mut input = ingress.device_ptr();
                let mut count = p.inputs.len() as u32;
                let mut v = values.device_ptr();
                card.launch(
                    INPUTS,
                    &layout(card, &input_entry, p.inputs.len())?,
                    &mut [
                        (&mut input as *mut u64).cast(),
                        (&mut count as *mut u32).cast(),
                        (&mut v as *mut u64).cast(),
                    ],
                )?;
            }
            for layer in &p.layers {
                for r in 0..p.regions {
                    card.copy_within(&status, 2 * r, &status, 2 * r + 1, 1)?;
                }
                let mut op =
                    ops.device_ptr() + (layer.start * core::mem::size_of::<WireOperation>()) as u64;
                let mut count = layer.len() as u32;
                let mut v = values.device_ptr();
                let mut s = status.device_ptr();
                card.launch(
                    ENTRY,
                    &layout(card, &entry, layer.len())?,
                    &mut [
                        (&mut op as *mut u64).cast(),
                        (&mut count as *mut u32).cast(),
                        (&mut v as *mut u64).cast(),
                        (&mut s as *mut u64).cast(),
                    ],
                )?;
            }
            let mut v = values.device_ptr();
            let mut i = indices.device_ptr();
            let mut count = p.result.len() as u32;
            let mut s = status.device_ptr();
            let mut r = selected.device_ptr();
            card.launch(
                RESULTS,
                &layout(card, &result_entry, p.result.len())?,
                &mut [
                    (&mut v as *mut u64).cast(),
                    (&mut i as *mut u64).cast(),
                    (&mut count as *mut u32).cast(),
                    (&mut s as *mut u64).cast(),
                    (&mut r as *mut u64).cast(),
                ],
            )?;
            Ok(())
        })?;
        stats.capture_ns += stamp.elapsed().as_nanos();
        Ok(Self {
            graph,
            _initial: initial,
            _values: values,
            _ops: ops,
            _indices: indices,
            selected,
            status,
            ingress,
            input_count: p.inputs.len(),
            available: Cell::new(true),
        })
    }
    pub(super) fn execute(
        &self,
        card: &Card,
        inputs: &[WireIngress],
        stats: &mut StageAccounting,
    ) -> Result<Vec<Rat>, SectionError> {
        if !self.available.replace(false) || inputs.len() != self.input_count {
            return Err(DeviceError::Launch {
                entry: INPUTS,
                clause: "a resident execution consumes fresh complete ingress while available",
            }
            .into());
        }
        let stamp = Instant::now();
        card.write(&self.ingress, 0, inputs)?;
        stats.ingress_upload_ns += stamp.elapsed().as_nanos();
        stats.input_values_uploaded += inputs.len();
        stats.input_bytes_uploaded += core::mem::size_of_val(inputs);
        let stamp = Instant::now();
        card.launch_graph(&self.graph)?;
        let refused = card
            .fetch(&self.status)?
            .chunks_exact(2)
            .fold(0, |a, s| a | s[0]);
        if refused != 0 {
            return Err(SectionError::Numerical { status: refused });
        }
        let image = card.fetch(&self.selected)?;
        stats.execute_fetch_ns += stamp.elapsed().as_nanos();
        self.available.set(true);
        Ok(image
            .into_iter()
            .map(|x| Rat::new(integer_from_wire(x.n), integer_from_wire(x.d)))
            .collect())
    }
}

impl LoweredArithmetic {
    /// Direct sum of independent numerical laws. Each region retains its own
    /// obstruction pair; a peer cannot suppress another region's arithmetic.
    pub(super) fn interconnect_independent(programs: &[&Self]) -> Result<Self, HnnError> {
        if programs.is_empty() {
            return refuse("an independent physical cohort is nonempty");
        }
        let mut initial = Vec::new();
        let mut result = Vec::new();
        let mut inputs = Vec::new();
        let mut offsets = Vec::new();
        let mut regions = 0usize;
        let mut host_bits = 0u64;
        for p in programs {
            let offset = u32::try_from(initial.len()).map_err(|_| HnnError::CountOverflow)?;
            let region = u32::try_from(regions).map_err(|_| HnnError::CountOverflow)?;
            offsets.push((offset, region));
            initial.extend_from_slice(&p.initial);
            for r in &p.result {
                result.push(WireResult {
                    slot: r.slot.checked_add(offset).ok_or(HnnError::CountOverflow)?,
                    region: r
                        .region
                        .checked_add(region)
                        .ok_or(HnnError::CountOverflow)?,
                });
            }
            for (slot, binding) in &p.inputs {
                inputs.push((
                    slot.checked_add(offset).ok_or(HnnError::CountOverflow)?,
                    binding.clone(),
                ));
            }
            regions = regions
                .checked_add(p.regions)
                .ok_or(HnnError::CountOverflow)?;
            host_bits = host_bits
                .checked_add(p.host_bits)
                .ok_or(HnnError::CountOverflow)?;
        }
        let mut operations = Vec::new();
        let mut layers = Vec::new();
        for level in 0..programs.iter().map(|p| p.layers.len()).max().unwrap_or(0) {
            let start = operations.len();
            for (p, (offset, region)) in programs.iter().zip(&offsets) {
                if let Some(layer) = p.layers.get(level) {
                    for op in &p.operations[layer.clone()] {
                        operations.push(WireOperation {
                            kind: op.kind,
                            a: op.a.checked_add(*offset).ok_or(HnnError::CountOverflow)?,
                            b: op.b.checked_add(*offset).ok_or(HnnError::CountOverflow)?,
                            out: op.out.checked_add(*offset).ok_or(HnnError::CountOverflow)?,
                            region: op
                                .region
                                .checked_add(*region)
                                .ok_or(HnnError::CountOverflow)?,
                        });
                    }
                }
            }
            layers.push(start..operations.len());
        }
        Ok(Self {
            initial,
            operations,
            layers,
            result,
            regions,
            inputs,
            host_bits,
        })
    }
}

pub(super) struct IndependentPhysicalSections<'c> {
    members: Vec<NativePhysicalSections<'c>>,
    slots: Vec<usize>,
    program: Option<LoweredArithmetic>,
    resident: Option<ResidentArithmetic<'c>>,
    ingress: Option<Vec<WireIngress>>,
    /// Numerical images have returned, but the native all-member publication has
    /// not acknowledged them. No subsequent preparation may cross this boundary.
    pub(super) awaiting_native_ack: bool,
    observes_stations: bool,
}

enum CohortImages {
    Blind(Vec<holonics::hnn::word::realization::PhysicalSectionImage>),
    Stations(Vec<holonics::hnn::word::realization::PhysicalStationSectionImage>),
}

impl<'c> NativePhysicalSections<'c> {
    /// Prepare complete independent native packets. Numerical input and existing
    /// issuance remain per member. The native caller admits additional_bits()
    /// before execute_independent; no allocation or motion happens here.
    pub fn prepare_independent(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<(), HnnError> {
        self.prepare_independent_scope(packets, false)
    }
    pub(super) fn prepare_independent_stations(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<(), HnnError> {
        self.prepare_independent_scope(packets, true)
    }
    fn prepare_independent_scope(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
        observes_stations: bool,
    ) -> Result<(), HnnError> {
        let stamp = Instant::now();
        let result = self.prepare_independent_inner(packets, observes_stations);
        self.stages.prepare_ns += stamp.elapsed().as_nanos();
        if result.is_err() {
            self.unavailable = true;
            self.cohort = None;
        }
        result
    }
    fn prepare_independent_inner(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
        observes_stations: bool,
    ) -> Result<(), HnnError> {
        if self.unavailable
            || self.prepared.is_some()
            || self.plans.iter().any(Option::is_some)
            || self.cohort.as_ref().is_some_and(|c| c.ingress.is_some())
            || packets.is_empty()
        {
            return refuse(
                "independent physical sections prepare on an available nonempty cohort owner",
            );
        }
        self.unavailable = true;
        if packets
            .iter()
            .any(|p| p.station_plan().is_some() != observes_stations)
        {
            return refuse(
                "an independent cohort declares all blind or all native station sections before motion",
            );
        }
        for (i, packet) in packets.iter().enumerate() {
            if packets[..i]
                .iter()
                .any(|other| packet.preparation_key().matches(other))
            {
                return refuse(
                    "independent physical members have distinct actual native execution issuances",
                );
            }
        }
        if self
            .cohort
            .as_ref()
            .is_none_or(|c| c.members.len() != packets.len())
        {
            self.cohort = Some(IndependentPhysicalSections {
                members: (0..packets.len())
                    .map(|_| NativePhysicalSections::new(self.card))
                    .collect(),
                slots: Vec::new(),
                program: None,
                resident: None,
                ingress: None,
                awaiting_native_ack: false,
                observes_stations,
            });
        }
        let cohort = self.cohort.as_mut().expect("cohort declared");
        cohort.observes_stations = observes_stations;
        let slots: Vec<_> = packets.iter().map(|p| slot(p)).collect();
        let mut changed = cohort.program.is_none() || slots != cohort.slots;
        for (index, packet) in packets.iter().enumerate() {
            let (previous, rest) = cohort.members.split_at_mut(index);
            let member = &mut rest[0];
            let before = member.stages.clone();
            // D(packet_i) = D(packet_j) implies the same scrubbed numerical law,
            // while encode_i reads the fresh inputs and key of packet_i. Search
            // only the current cohort's bounded existing owners, not an archive.
            let candidates = previous
                .iter()
                .filter_map(|m| m.plans[slots[index]].as_ref());
            changed |= member.prepare_reusing(packet, candidates)?;
            self.stages.compilations += member.stages.compilations - before.compilations;
            self.stages.law_reuses += member.stages.law_reuses - before.law_reuses;
            self.stages.shared_law_reuses +=
                member.stages.shared_law_reuses - before.shared_law_reuses;
            self.stages.descriptor_ns += member.stages.descriptor_ns - before.descriptor_ns;
            self.stages.compile_ns += member.stages.compile_ns - before.compile_ns;
            self.stages.lower_ns += member.stages.lower_ns - before.lower_ns;
        }
        if changed {
            let programs = cohort
                .members
                .iter()
                .zip(&slots)
                .map(|(m, s)| m.plans[*s].as_ref().expect("prepared law").program.as_ref())
                .collect::<Vec<_>>();
            cohort.program = Some(LoweredArithmetic::interconnect_independent(&programs)?);
            cohort.resident = None;
            cohort.slots = slots;
        }
        let mut ingress = Vec::new();
        let mut offset = 0u32;
        for member in &cohort.members {
            let pending = member
                .prepared
                .as_ref()
                .expect("each actual member prepared");
            for input in &pending.ingress {
                ingress.push(WireIngress {
                    slot: input
                        .slot
                        .checked_add(offset)
                        .ok_or(HnnError::CountOverflow)?,
                    value: input.value,
                });
            }
            let p = &member.plans[pending.slot]
                .as_ref()
                .expect("member law")
                .program;
            offset = offset
                .checked_add(u32::try_from(p.initial.len()).map_err(|_| HnnError::CountOverflow)?)
                .ok_or(HnnError::CountOverflow)?;
        }
        let p = cohort.program.as_ref().expect("cohort lowered");
        let (local, census) = p
            .kernel_workspace(self.card)
            .map_err(|_| HnnError::Unadmitted {
                reason: "independent physical grid fits actual kernel census",
            })?;
        let resident_extra = p
            .initial
            .len()
            .checked_mul(core::mem::size_of::<WireRatio>())
            .and_then(|x| {
                x.checked_add(p.inputs.len().max(1) * core::mem::size_of::<WireIngress>())
            })
            .ok_or(HnnError::CountOverflow)?;
        let mut bits = p
            .bytes()?
            .checked_add(resident_extra as u64)
            .and_then(|x| x.checked_mul(3))
            .and_then(|x| x.checked_add(local))
            .and_then(|x| x.checked_mul(8))
            .and_then(|x| x.checked_add(p.host_bits))
            .ok_or(HnnError::CountOverflow)?;
        for member in &cohort.members {
            bits = bits
                .checked_add(member.workspace_bits)
                .ok_or(HnnError::CountOverflow)?;
        }
        bits = bits
            .checked_add(
                (core::mem::size_of::<Self>()
                    + core::mem::size_of::<IndependentPhysicalSections>()
                    + core::mem::size_of_val(ingress.as_slice())) as u64
                    * 8,
            )
            .ok_or(HnnError::CountOverflow)?;
        self.workspace_bits = bits;
        self.operation_count = p.operations.len();
        self.arithmetic_levels = p.layers.len();
        self.wire_bytes_bound_peak = self.wire_bytes_bound_peak.max(p.bytes()?);
        self.kernel_workspace_bytes_bound_peak = self.kernel_workspace_bytes_bound_peak.max(local);
        self.kernel_census = Some(census);
        cohort.ingress = Some(ingress);
        self.stages.preparations += packets.len();
        self.unavailable = false;
        Ok(())
    }
    /// All numerical images are returned together. Any member/runtime/decode
    /// refusal releases none. Native import/ack authority stays with the caller.
    pub fn execute_independent(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<holonics::hnn::word::realization::PhysicalSectionImage>, HnnError> {
        let stamp = Instant::now();
        let result = match self.execute_independent_inner(packets, false) {
            Ok(CohortImages::Blind(images)) => Ok(images),
            Ok(CohortImages::Stations(_)) => {
                self.unavailable = true;
                refuse("blind cohort execution cannot discard station observations")
            }
            Err(error) => Err(error),
        };
        self.stages.execute_ns += stamp.elapsed().as_nanos();
        result
    }
    pub(super) fn execute_independent_stations(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<holonics::hnn::word::realization::PhysicalStationSectionImage>, HnnError> {
        let stamp = Instant::now();
        let result = match self.execute_independent_inner(packets, true) {
            Ok(CohortImages::Stations(images)) => Ok(images),
            Ok(CohortImages::Blind(_)) => {
                self.unavailable = true;
                refuse("station cohort execution must return its declared observations")
            }
            Err(error) => Err(error),
        };
        self.stages.execute_ns += stamp.elapsed().as_nanos();
        result
    }
    fn execute_independent_inner(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
        observes_stations: bool,
    ) -> Result<CohortImages, HnnError> {
        if self.unavailable {
            return refuse(
                "independent physical device is unavailable after an unacknowledged boundary",
            );
        }
        self.unavailable = true;
        let c = self.cohort.as_mut().ok_or(HnnError::Unadmitted {
            reason: "independent physical execution requires its prepared cohort",
        })?;
        if c.observes_stations != observes_stations
            || c.members.len() != packets.len()
            || c.members
                .iter()
                .zip(packets)
                .any(|(m, p)| m.prepared.as_ref().is_none_or(|s| !s.key.matches(p)))
        {
            return refuse(
                "every independent physical member retains its own same native issuance",
            );
        }
        let ingress = c.ingress.take().ok_or(HnnError::Unadmitted {
            reason: "a physical cohort consumes fresh admitted ingress exactly once",
        })?;
        for member in &mut c.members {
            member.unavailable = true;
        }
        let p = c.program.as_ref().expect("prepared cohort law");
        if c.resident.is_none() {
            c.resident = Some(
                ResidentArithmetic::new(self.card, p, &mut self.stages).map_err(|e| {
                    self.last_error = Some(e);
                    HnnError::Unadmitted {
                        reason: "independent resident construction refused",
                    }
                })?,
            );
            self.stages.resident_builds += 1;
        } else {
            self.stages.resident_reuses += 1;
        }
        let values = c
            .resident
            .as_ref()
            .expect("resident cohort")
            .execute(self.card, &ingress, &mut self.stages)
            .map_err(|e| {
                self.last_error = Some(e);
                HnnError::Unadmitted {
                    reason: "independent resident physical execution refused",
                }
            })?;
        let mut offset = 0usize;
        let mut images = Vec::new();
        let mut station_images = Vec::new();
        let stamp = Instant::now();
        for ((member, slot), packet) in c.members.iter_mut().zip(&c.slots).zip(packets) {
            let prepared = member
                .prepared
                .take()
                .expect("all same-native keys checked before launch");
            debug_assert_eq!(prepared.slot, *slot);
            let plan = member.plans[*slot].as_ref().expect("member law");
            let end = offset
                .checked_add(plan.outputs.len())
                .ok_or(HnnError::CountOverflow)?;
            let selected = values[offset..end].to_vec();
            let samples = plan
                .section
                .decode_station(&plan.outputs, &selected, packet)?;
            let output = plan.section.decode(&plan.outputs, selected, packet)?;
            offset = end;
            if observes_stations {
                station_images.push(packet.station_image(
                    output,
                    samples.ok_or(HnnError::Unadmitted {
                        reason: "every station cohort member returns its actual preadvance samples",
                    })?,
                )?);
            } else {
                if samples.is_some() {
                    return refuse("a blind cohort does not discard station samples");
                }
                images.push(packet.image(output));
            }
            member.unavailable = false;
            member.completed_sections = member
                .completed_sections
                .checked_add(1)
                .ok_or(HnnError::CountOverflow)?;
        }
        if offset != values.len() {
            return refuse("every independent selected output belongs to exactly one member");
        }
        self.stages.decode_ns += stamp.elapsed().as_nanos();
        self.stages.operations_total = self
            .stages
            .operations_total
            .checked_add(p.operations.len())
            .ok_or(HnnError::CountOverflow)?;
        self.stages.levels_total = self
            .stages
            .levels_total
            .checked_add(p.layers.len())
            .ok_or(HnnError::CountOverflow)?;
        self.completed_sections = self
            .completed_sections
            .checked_add(packets.len())
            .ok_or(HnnError::CountOverflow)?;
        self.unavailable = false;
        Ok(if observes_stations {
            CohortImages::Stations(station_images)
        } else {
            CohortImages::Blind(images)
        })
    }
}
