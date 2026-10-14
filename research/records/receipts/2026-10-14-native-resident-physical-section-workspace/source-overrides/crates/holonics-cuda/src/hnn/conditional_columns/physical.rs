//! The native physical section, lowered as exact commuting arithmetic levels.
//!
//! Coefficients, codecs and clock phases come only from `PhysicalSectionPacket`.
//! A level reads completed operands and writes one disjoint result per thread.
//! Intermediate storage is reused after its last consumer; no per-tick state
//! history is retained. Only the selected last crossing and additive folds leave
//! the card. This is a realization of native physical laws, not a host replay.

use super::{WireInteger, wire};
use crate::cuda::Dim3;
use crate::hnn::{Card, DeviceError, EntryCensus, Layout, Realization};
use holonics::hnn::HnnError;
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer};
use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, Zero};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ffi::c_void;
use std::rc::Rc;

const ENTRY: &str = "hnn_physical_operations";
const RESULTS: &str = "hnn_physical_results";
mod law;
#[cfg(test)]
mod tests;

#[derive(Debug, thiserror::Error)]
pub enum SectionError {
    #[error(transparent)]
    Device(#[from] DeviceError),
    #[error("the resident physical section refused its exact carrier/certificate: status {status}")]
    Numerical { status: u32 },
}

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct WireRatio {
    n: WireInteger,
    d: WireInteger,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct WireOperation {
    kind: u32,
    a: u32,
    b: u32,
    out: u32,
}

#[derive(Clone)]
struct Scalar {
    id: usize,
    program: Rc<RefCell<Arithmetic>>,
}

struct Operation {
    kind: u32,
    a: usize,
    b: usize,
    out: usize,
    level: usize,
}

#[derive(Default)]
struct Arithmetic {
    initial: Vec<Option<Rat>>,
    constants: BTreeMap<Rat, usize>,
    levels: Vec<usize>,
    operations: Vec<Operation>,
}

impl Scalar {
    fn c(&self, value: Rat) -> Self {
        let mut p = self.program.borrow_mut();
        let id = match p.constants.get(&value) {
            Some(id) => *id,
            None => {
                let id = p.initial.len();
                p.initial.push(Some(value.clone()));
                p.levels.push(0);
                p.constants.insert(value, id);
                id
            }
        };
        Self {
            id,
            program: self.program.clone(),
        }
    }
    fn op(&self, kind: u32, b: &Self) -> Self {
        debug_assert!(Rc::ptr_eq(&self.program, &b.program));
        let mut p = self.program.borrow_mut();
        let id = p.initial.len();
        let level = 1 + p.levels[self.id].max(p.levels[b.id]);
        p.initial.push(None);
        p.levels.push(level);
        p.operations.push(Operation {
            kind,
            a: self.id,
            b: b.id,
            out: id,
            level,
        });
        Self {
            id,
            program: self.program.clone(),
        }
    }
    fn add(&self, b: &Self) -> Self {
        self.op(0, b)
    }
    fn sub(&self, b: &Self) -> Self {
        self.op(1, b)
    }
    fn mul(&self, b: &Self) -> Self {
        self.op(2, b)
    }
    fn div(&self, b: &Self) -> Self {
        self.op(3, b)
    }
    fn abs(&self) -> Self {
        self.op(4, self)
    }
    fn max(&self, b: &Self) -> Self {
        self.op(5, b)
    }
    fn nearest(&self) -> Self {
        self.op(6, self)
    }
    fn ceil(&self) -> Self {
        self.op(7, self)
    }
    fn equal(&self, b: &Self) {
        self.op(8, b);
    }
    fn at_most(&self, b: &Self) {
        self.op(9, b);
    }
    fn bits(&self) -> Self {
        self.op(11, self)
    }
    fn scale(&self, x: &Rat) -> Self {
        self.mul(&self.c(x.clone()))
    }
    fn neg(&self) -> Self {
        self.c(Rat::zero()).sub(self)
    }
}

fn root() -> Scalar {
    let program = Rc::new(RefCell::new(Arithmetic::default()));
    let scalar = Scalar { id: 0, program };
    scalar.c(Rat::zero())
}
fn sum(z: &Scalar, xs: impl IntoIterator<Item = Scalar>) -> Scalar {
    // A balanced exact sum exposes independent branches. Checked intermediate
    // overflow refuses; neither the sum nor the native grain is approximated.
    let mut xs: Vec<_> = xs.into_iter().collect();
    if xs.is_empty() {
        return z.c(Rat::zero());
    }
    while xs.len() > 1 {
        xs = xs
            .chunks(2)
            .map(|p| {
                if p.len() == 2 {
                    p[0].add(&p[1])
                } else {
                    p[0].clone()
                }
            })
            .collect();
    }
    xs.remove(0)
}
fn add(a: &[Scalar], b: &[Scalar]) -> Vec<Scalar> {
    a.iter().zip(b).map(|(a, b)| a.add(b)).collect()
}
fn sub(a: &[Scalar], b: &[Scalar]) -> Vec<Scalar> {
    a.iter().zip(b).map(|(a, b)| a.sub(b)).collect()
}
fn scale(a: &[Scalar], x: &Rat) -> Vec<Scalar> {
    a.iter().map(|a| a.scale(x)).collect()
}
fn dot(z: &Scalar, a: &[Scalar], b: &[Scalar]) -> Scalar {
    sum(z, a.iter().zip(b).map(|(a, b)| a.mul(b)))
}
fn l1(z: &Scalar, a: &[Scalar]) -> Scalar {
    sum(z, a.iter().map(Scalar::abs))
}
fn sup(z: &Scalar, a: &[Scalar]) -> Scalar {
    a.iter().fold(z.c(Rat::zero()), |m, a| m.max(&a.abs()))
}
fn apply(z: &Scalar, m: &ExactRatMatrix, x: &[Scalar]) -> Vec<Scalar> {
    assert_eq!(m.columns(), x.len(), "native matrix shape was admitted");
    (0..m.rows())
        .map(|i| {
            sum(
                z,
                (0..m.columns()).filter_map(|j| {
                    let a = m.get(i, j).expect("in shape");
                    (!a.is_zero()).then(|| x[j].scale(a))
                }),
            )
        })
        .collect()
}
fn quadratic(z: &Scalar, m: &ExactRatMatrix, x: &[Scalar]) -> Scalar {
    dot(z, x, &apply(z, m, x))
}
fn split(image: &[Scalar], remainder: &[Scalar], unit: Option<&Rat>) -> (Vec<Scalar>, Vec<Scalar>) {
    match unit {
        None => (image.to_vec(), remainder.to_vec()),
        Some(q) => image
            .iter()
            .zip(remainder)
            .map(|(x, r)| {
                let y = x.add(r);
                let c = y.div(&y.c(q.clone())).nearest().scale(q);
                let next = y.sub(&c);
                (c, next)
            })
            .unzip(),
    }
}

struct LoweredArithmetic {
    initial: Vec<WireRatio>,
    operations: Vec<WireOperation>,
    layers: Vec<std::ops::Range<usize>>,
    result: Vec<u32>,
    host_bits: u64,
}

impl Arithmetic {
    fn lower(&self, outputs: &[Scalar]) -> Result<LoweredArithmetic, HnnError> {
        let n = self.initial.len();
        let mut last = self.levels.clone();
        for op in &self.operations {
            last[op.a] = last[op.a].max(op.level);
            last[op.b] = last[op.b].max(op.level);
        }
        for out in outputs {
            last[out.id] = usize::MAX;
        }
        let mut release: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (id, t) in last.iter().enumerate() {
            if *t != usize::MAX {
                release.entry(*t).or_default().push(id);
            }
        }
        let mut mapping = vec![usize::MAX; n];
        let mut cells = Vec::new();
        for (id, value) in self.initial.iter().enumerate() {
            if let Some(value) = value {
                mapping[id] = cells.len();
                cells.push(WireRatio {
                    n: wire(value.numer()).map_err(native_carrier)?,
                    d: wire(value.denom()).map_err(native_carrier)?,
                });
            }
        }
        let zero = WireRatio {
            n: WireInteger::default(),
            d: wire(&BigInt::one()).map_err(native_carrier)?,
        };
        let mut by_level: BTreeMap<usize, Vec<&Operation>> = BTreeMap::new();
        for op in &self.operations {
            by_level.entry(op.level).or_default().push(op);
        }
        let mut free = Vec::new();
        let mut operations = Vec::new();
        let mut layers = Vec::new();
        let mut previous = 0;
        for (level, ops) in by_level {
            for (_, ids) in release.range(previous..level) {
                for id in ids {
                    if mapping[*id] != usize::MAX {
                        free.push(mapping[*id]);
                    }
                }
            }
            previous = level;
            let start = operations.len();
            // No output aliases any operand in this level, including operands
            // whose last consumer is here. They become free at the next level.
            for op in ops {
                let slot = free.pop().unwrap_or_else(|| {
                    let id = cells.len();
                    cells.push(zero);
                    id
                });
                mapping[op.out] = slot;
                operations.push(WireOperation {
                    kind: op.kind,
                    a: u32::try_from(mapping[op.a]).map_err(|_| HnnError::CountOverflow)?,
                    b: u32::try_from(mapping[op.b]).map_err(|_| HnnError::CountOverflow)?,
                    out: u32::try_from(slot).map_err(|_| HnnError::CountOverflow)?,
                });
            }
            layers.push(start..operations.len());
        }
        let result = outputs
            .iter()
            .map(|s| u32::try_from(mapping[s.id]).map_err(|_| HnnError::CountOverflow))
            .collect::<Result<Vec<_>, _>>()?;
        // Keep the symbolic lowering, its exact constants, allocator maps and
        // device staging in the native additional-workspace admission.
        let host_bits = self
            .initial
            .iter()
            .flatten()
            .map(|x| x.numer().bits() + x.denom().bits())
            .sum::<u64>()
            .checked_add(
                u64::try_from(
                    n.checked_mul(
                        core::mem::size_of::<Option<Rat>>() + core::mem::size_of::<usize>() * 3,
                    )
                    .and_then(|a| {
                        a.checked_add(self.operations.len() * core::mem::size_of::<Operation>())
                    })
                    .ok_or(HnnError::CountOverflow)?,
                )
                .map_err(|_| HnnError::CountOverflow)?
                .checked_mul(8)
                .ok_or(HnnError::CountOverflow)?,
            )
            .ok_or(HnnError::CountOverflow)?;
        Ok(LoweredArithmetic {
            initial: cells,
            operations,
            layers,
            result,
            host_bits,
        })
    }
}
fn native_carrier(_: super::ColumnError) -> HnnError {
    HnnError::Unadmitted {
        reason: "the physical section exceeds its checked 256-bit exact realization",
    }
}
fn integer_from_wire(x: WireInteger) -> BigInt {
    BigInt::from_biguint(
        if x.negative == 0 {
            Sign::Plus
        } else {
            Sign::Minus
        },
        num_bigint::BigUint::new(x.limb.to_vec()),
    )
}

impl LoweredArithmetic {
    fn kernel_workspace(&self, card: &Card) -> Result<(u64, [EntryCensus; 2]), DeviceError> {
        let entries = [card.entry(ENTRY)?, card.entry(RESULTS)?];
        let extent = |cells: usize, entry: &EntryCensus| -> Result<u64, DeviceError> {
            let threads = card
                .census()
                .warp
                .min(entry.max_threads_per_block)
                .min(card.census().max_threads_per_block) as usize;
            if threads == 0 {
                return Err(DeviceError::Launch {
                    entry: entry.name,
                    clause: "the prepared kernel has at least one thread",
                });
            }
            let blocks = cells.div_ceil(threads);
            if blocks > card.census().max_grid.x as usize {
                return Err(DeviceError::Launch {
                    entry: entry.name,
                    clause: "the prepared kernel fits the actual grid",
                });
            }
            blocks
                .checked_mul(threads)
                .and_then(|n| n.checked_mul(entry.local_octets))
                .and_then(|n| u64::try_from(n).ok())
                .ok_or(DeviceError::Launch {
                    entry: entry.name,
                    clause: "the lowered per-thread workspace fits its exact byte carrier",
                })
        };
        // Levels and final gather execute in order, so their workspaces do not
        // coexist. Full rounded grid extent is a conservative bound on the
        // resident subset; it is derived from the actual lowered entries.
        let main = self.layers.iter().map(|l| l.len()).max().unwrap_or(0);
        let bound = extent(main, &entries[0])?.max(extent(self.result.len(), &entries[1])?);
        Ok((bound, entries))
    }
    fn bytes(&self) -> Result<u64, HnnError> {
        let raw = self
            .initial
            .len()
            .checked_mul(core::mem::size_of::<WireRatio>())
            .and_then(|x| {
                x.checked_add(self.operations.len() * core::mem::size_of::<WireOperation>())
            })
            .and_then(|x| {
                x.checked_add(
                    self.result.len()
                        * (core::mem::size_of::<WireRatio>() + core::mem::size_of::<u32>()),
                )
            })
            .and_then(|x| x.checked_add(8))
            .ok_or(HnnError::CountOverflow)?;
        u64::try_from(raw).map_err(|_| HnnError::CountOverflow)
    }
    fn execute(&self, card: &Card) -> Result<Vec<Rat>, SectionError> {
        let values = card.upload(&self.initial)?;
        let ops = card.upload(&self.operations)?;
        let indices = card.upload(&self.result)?;
        let selected = card.upload(&vec![
            WireRatio {
                n: WireInteger::default(),
                d: wire(&BigInt::one()).expect("one fits its carrier")
            };
            self.result.len()
        ])?;
        let status = card.upload(&[0u32, 0u32])?;
        let entry = card.entry(ENTRY)?;
        let result_entry = card.entry(RESULTS)?;
        let threads = card
            .census()
            .warp
            .min(entry.max_threads_per_block)
            .min(card.census().max_threads_per_block);
        if threads == 0 {
            return Err(DeviceError::Launch {
                entry: ENTRY,
                clause: "a physical arithmetic level has at least one thread",
            }
            .into());
        }
        let result_threads = card
            .census()
            .warp
            .min(result_entry.max_threads_per_block)
            .min(card.census().max_threads_per_block);
        let mut result_count =
            u32::try_from(self.result.len()).map_err(|_| DeviceError::Launch {
                entry: RESULTS,
                clause: "the selected result fits its wire",
            })?;
        if result_threads == 0
            || result_count == 0
            || result_count.div_ceil(result_threads) > card.census().max_grid.x
        {
            return Err(DeviceError::Launch {
                entry: RESULTS,
                clause: "the selected result fits the actual device extent",
            }
            .into());
        }
        let result_layout = Layout {
            grid: Dim3::x(result_count.div_ceil(result_threads)),
            block: Dim3::x(result_threads),
            shared: 0,
            realization: Realization::ArithmeticCells {
                cells: u64::from(result_count),
                threads: result_threads,
            },
        };
        let graph = card.capture(|| {
            for layer in &self.layers {
                // One immutable prior-level obstruction word. Copy stays on
                // this Card and becomes a graph edge; it is never a bus read.
                card.copy_within(&status, 0, &status, 1, 1)?;
                let mut count = u32::try_from(layer.len()).map_err(|_| DeviceError::Launch {
                    entry: ENTRY,
                    clause: "a level fits its wire",
                })?;
                let blocks = count.div_ceil(threads);
                if blocks > card.census().max_grid.x {
                    return Err(DeviceError::Launch {
                        entry: ENTRY,
                        clause: "a level fits the actual grid",
                    });
                }
                let layout = Layout {
                    grid: Dim3::x(blocks),
                    block: Dim3::x(threads),
                    shared: 0,
                    realization: Realization::ArithmeticCells {
                        cells: u64::from(count),
                        threads,
                    },
                };
                let mut p = ops.device_ptr()
                    + u64::try_from(layer.start * core::mem::size_of::<WireOperation>()).map_err(
                        |_| DeviceError::Launch {
                            entry: ENTRY,
                            clause: "level offset fits",
                        },
                    )?;
                let mut v = values.device_ptr();
                let mut s = status.device_ptr();
                card.launch(
                    ENTRY,
                    &layout,
                    &mut [
                        (&mut p as *mut u64).cast::<c_void>(),
                        (&mut count as *mut u32).cast(),
                        (&mut v as *mut u64).cast(),
                        (&mut s as *mut u64).cast(),
                    ],
                )?;
            }
            let mut v = values.device_ptr();
            let mut i = indices.device_ptr();
            let mut s = status.device_ptr();
            let mut r = selected.device_ptr();
            card.launch(
                RESULTS,
                &result_layout,
                &mut [
                    (&mut v as *mut u64).cast(),
                    (&mut i as *mut u64).cast(),
                    (&mut result_count as *mut u32).cast(),
                    (&mut s as *mut u64).cast(),
                    (&mut r as *mut u64).cast(),
                ],
            )?;
            Ok(())
        })?;
        card.launch_graph(&graph)?;
        // The first read fences the WHOLE section. Runtime uncertainty is an
        // error; the caller poisons its native realization before returning it.
        let refused = card.fetch(&status)?[0];
        if refused != 0 {
            return Err(SectionError::Numerical { status: refused });
        }
        let image = card.fetch(&selected)?;
        Ok(image
            .into_iter()
            .map(|x| Rat::new(integer_from_wire(x.n), integer_from_wire(x.d)))
            .collect())
    }
}

// One immutable numerical preparation under the existing native issuance.
struct PreparedPhysicalSection {
    key: holonics::hnn::word::realization::PhysicalSectionPreparationKey,
    section: law::Section,
    outputs: Vec<Scalar>,
    program: LoweredArithmetic,
}

/// Whole-section device realization. The native physical owner is the sole
/// consumer and publisher. Unsupported station/World sections still refuse at
/// that owner. No per-tick adapter or implicit host implementation is used.
pub struct NativePhysicalSections<'c> {
    card: &'c Card,
    unavailable: bool,
    workspace_bits: u64,
    last_error: Option<SectionError>,
    prepared: Option<PreparedPhysicalSection>,
    pub completed_sections: usize,
    pub operation_count: usize,
    pub arithmetic_levels: usize,
    /// Exact wire-array extent reserved by preparation, including attempted
    /// sections. This is a software allocation bound, not whole-device VRAM.
    pub wire_bytes_bound_peak: u64,
    /// Lowered local-memory bound from actual entry census and rounded grids.
    pub kernel_workspace_bytes_bound_peak: u64,
    pub kernel_census: Option<[EntryCensus; 2]>,
}
impl<'c> NativePhysicalSections<'c> {
    pub fn new(card: &'c Card) -> Self {
        Self {
            card,
            unavailable: false,
            workspace_bits: 0,
            last_error: None,
            prepared: None,
            completed_sections: 0,
            operation_count: 0,
            arithmetic_levels: 0,
            wire_bytes_bound_peak: 0,
            kernel_workspace_bytes_bound_peak: 0,
            kernel_census: None,
        }
    }
    pub fn is_available(&self) -> bool {
        !self.unavailable
    }
    pub fn last_error(&self) -> Option<&SectionError> {
        self.last_error.as_ref()
    }
    #[cfg(test)]
    pub(super) fn replace_preparation_key(
        &mut self,
        key: holonics::hnn::word::realization::PhysicalSectionPreparationKey,
    ) {
        self.prepared
            .as_mut()
            .expect("the negative control prepared its actual candidate")
            .key = key;
    }
}
impl holonics::hnn::word::variation::ConditionalColumnRealization for NativePhysicalSections<'_> {
    fn advance(
        &mut self,
        _: &holonics::hnn::word::variation::ConditionalColumnTick<'_>,
    ) -> Result<holonics::hnn::word::variation::ConditionalColumnImage, HnnError> {
        refuse("a physical-section realization consumes the complete admitted native section")
    }
    fn additional_bits(&self) -> Result<u64, HnnError> {
        Ok(self.workspace_bits)
    }
    fn invalidate(&mut self) {
        self.unavailable = true;
        self.prepared = None;
    }
    fn realizes_physical_sections(&self) -> bool {
        true
    }
    fn prepare_physical_section(
        &mut self,
        packet: &holonics::hnn::word::realization::PhysicalSectionPacket<'_>,
    ) -> Result<(), HnnError> {
        if self.unavailable || self.prepared.is_some() {
            return refuse(
                "a physical section prepares only on an available backend with no unconsumed prepared owner",
            );
        }
        // This is compilation of immutable coefficients/levels only. No Card
        // allocation, graph submission or native motion occurs before the
        // caller admits this ACTUAL packet's complete workspace reading.
        self.unavailable = true;
        let section = law::Section::compile(packet)?;
        let outputs = section.outputs();
        let program = section.lower(&outputs)?;
        let bytes = program.bytes()?;
        let (kernel_workspace,kernel_census)=program.kernel_workspace(self.card).map_err(|error|{
            self.last_error=Some(SectionError::Device(error));
            HnnError::Unadmitted {reason:"the physical kernel census/extent refuses before native workspace admission"}
        })?;
        // Initial upload and result staging coexist with the device image. The
        // exact symbolic compiler and its native constants are charged as well.
        self.workspace_bits = bytes
            .checked_mul(3)
            .and_then(|x| x.checked_mul(8))
            .and_then(|x| x.checked_add(program.host_bits))
            .and_then(|x| {
                kernel_workspace
                    .checked_mul(8)
                    .and_then(|k| x.checked_add(k))
            })
            .and_then(|x| {
                x.checked_add(
                    ((core::mem::size_of::<PreparedPhysicalSection>()
                        + core::mem::size_of::<Self>()) as u64)
                        * 8,
                )
            })
            .ok_or(HnnError::CountOverflow)?;
        self.operation_count = program.operations.len();
        self.arithmetic_levels = program.layers.len();
        self.wire_bytes_bound_peak = self.wire_bytes_bound_peak.max(bytes);
        self.kernel_workspace_bytes_bound_peak =
            self.kernel_workspace_bytes_bound_peak.max(kernel_workspace);
        self.kernel_census = Some(kernel_census);
        self.prepared = Some(PreparedPhysicalSection {
            key: packet.preparation_key(),
            section,
            outputs,
            program,
        });
        self.unavailable = false;
        Ok(())
    }
    fn execute_physical_section(
        &mut self,
        packet: &holonics::hnn::word::realization::PhysicalSectionPacket<'_>,
    ) -> Result<holonics::hnn::word::realization::PhysicalSectionImage, HnnError> {
        if self.unavailable {
            return refuse(
                "the physical-section device state is unavailable after an unacknowledged boundary",
            );
        }
        self.unavailable = true;
        let prepared=self.prepared.take().ok_or(HnnError::Unadmitted {
            reason:"the physical section executes only its actual previously prepared and admitted owner"})?;
        if !prepared.key.matches(packet) {
            return refuse(
                "a prepared physical section belongs to this same native common issuance",
            );
        }
        let PreparedPhysicalSection {
            key: _,
            section,
            outputs,
            program,
        } = prepared;
        // The unique prepared owner is consumed before movement. A runtime or
        // native import/publication error cannot reuse it as its predecessor.
        let values = program.execute(self.card).map_err(|error| {
            self.last_error = Some(error);
            HnnError::Unadmitted {
                reason: "the checked resident physical execution or its device runtime refused",
            }
        })?;
        let output = section.decode(&outputs, values)?;
        self.completed_sections = self
            .completed_sections
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        self.unavailable = false;
        Ok(packet.image(output))
    }
}
