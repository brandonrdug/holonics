//! Exact numerical realization of the local response's prepared Gram contraction.
//!
//! `decode(sum(products(encode(D,M)))) = sum_r D_r M D_r^T`.
//! The native owner keeps preparation, local rate, priors, split/carry, refinement,
//! physical admission and publication. This owner consumes the complete contemporary
//! operands on every call; a prior publication never stands in for new material.
//! Each device thread owns one product or one reduction cell. Runtime limb extent
//! bounds every intermediate by the absolute sum; no rational remainder is dropped.

use super::DeviceError;
use super::card::{Card, CardBuffer, Layout, Realization};
use crate::cuda::Dim3;
use holonics::hnn::HnnError;
use holonics::ratio::Rat;
use num_bigint::{BigInt, Sign};
use num_traits::{One, Zero};
use std::ffi::c_void;
use std::time::Instant;

mod chart;
use chart::ChartWorkspace;

const PRODUCTS: &str = "hnn_learner_gram_products";
const REDUCE: &str = "hnn_learner_gram_reduce";

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Term {
    a: u32,
    b: u32,
    c: u32,
}

fn refuse<T>(what: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Realization { what })
}

fn lcm(a: &BigInt, b: &BigInt) -> BigInt {
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_zero() {
        let r = x % &y;
        x = y;
        y = r;
    }
    a / x * b
}

/// A value-preserving integer chart of one actual prepared contraction.
struct PreparedGram {
    operands: Vec<u32>,
    signs: Vec<u32>,
    terms: Vec<Term>,
    limbs: usize,
    denominator: BigInt,
}

impl PreparedGram {
    fn new(rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Result<Self, HnnError> {
        let n = metric.len();
        if metric.iter().any(|r| r.len() != n) || rows.iter().any(|r| r.len() != n) {
            return refuse("the complete local direction and Gram have equal dimensions");
        }
        let d = rows
            .iter()
            .flatten()
            .fold(BigInt::one(), |d, x| lcm(&d, x.denom()));
        let g = metric
            .iter()
            .flatten()
            .fold(BigInt::one(), |g, x| lcm(&g, x.denom()));
        let integers: Vec<_> = rows
            .iter()
            .flatten()
            .map(|x| x.numer() * (&d / x.denom()))
            .chain(
                metric
                    .iter()
                    .flatten()
                    .map(|x| x.numer() * (&g / x.denom())),
            )
            .collect();
        let offset = rows.len().checked_mul(n).ok_or(HnnError::CountOverflow)?;
        let mut terms = Vec::new();
        for r in 0..rows.len() {
            for i in 0..n {
                for j in 0..n {
                    let indices = [r * n + i, offset + i * n + j, r * n + j];
                    if indices.iter().any(|&k| integers[k].is_zero()) {
                        continue;
                    }
                    let [a, b, c] = indices.map(u32::try_from);
                    terms.push(Term {
                        a: a.map_err(|_| HnnError::CountOverflow)?,
                        b: b.map_err(|_| HnnError::CountOverflow)?,
                        c: c.map_err(|_| HnnError::CountOverflow)?,
                    });
                }
            }
        }
        u32::try_from(terms.len()).map_err(|_| HnnError::CountOverflow)?;
        // Each product has <= 3B bits; every partial sum has <= 3B+ceil(log2 T).
        // One extra bit covers the absolute bound, including exact powers of two.
        let b = integers.iter().map(BigInt::bits).max().unwrap_or(0);
        let t = terms.len().max(1);
        let sum_bits = usize::BITS - (t - 1).leading_zeros();
        let bits = b
            .checked_mul(3)
            .and_then(|x| x.checked_add(u64::from(sum_bits) + 1))
            .ok_or(HnnError::CountOverflow)?;
        let limbs =
            usize::try_from(bits.div_ceil(32).max(1)).map_err(|_| HnnError::CountOverflow)?;
        u32::try_from(limbs).map_err(|_| HnnError::CountOverflow)?;
        let words = integers
            .len()
            .checked_mul(limbs)
            .ok_or(HnnError::CountOverflow)?;
        let mut operands = vec![0; words];
        let mut signs = Vec::with_capacity(integers.len());
        for (i, x) in integers.iter().enumerate() {
            let (sign, digits) = x.to_u32_digits();
            operands[i * limbs..i * limbs + digits.len()].copy_from_slice(&digits);
            signs.push(u32::from(sign == Sign::Minus));
        }
        Ok(Self {
            operands,
            signs,
            terms,
            limbs,
            denominator: &d * &d * g,
        })
    }
}

/// Whole call readings include exact chart formation, transfers, launches, all
/// synchronization, decoding and normalization. They are apparatus measurements.
#[derive(Clone, Debug, Default)]
pub struct LearnerTiming {
    pub whole_ns: u128,
    pub packing_ns: u128,
    pub allocation_ns: u128,
    pub upload_ns: u128,
    pub submission_ns: u128,
    pub fetch_sync_ns: u128,
    pub decode_ns: u128,
    pub uploaded_bytes: usize,
    pub downloaded_bytes: usize,
    pub resident_bytes: usize,
    pub product_cells: usize,
    pub limbs_per_integer: usize,
    pub launches: usize,
    /// The exact common-denominator decoder stays on the host, with no rounded fibre.
    pub decoder_bits: u64,
    pub workspace_replaced: bool,
}

struct Workspace<'c> {
    operands: CardBuffer<'c, u32>,
    signs: CardBuffer<'c, u32>,
    terms: CardBuffer<'c, Term>,
    values: [CardBuffer<'c, u32>; 2],
    value_signs: [CardBuffer<'c, u32>; 2],
    status: CardBuffer<'c, u32>,
    shape: (usize, usize, usize),
    resident_bytes: usize,
}

/// Reusable device storage. Shape and precision changes replace the workspace
/// before launch; every call uploads its current exact material and direction.
pub struct ResidentGram<'c> {
    card: &'c Card,
    workspace: Option<Workspace<'c>>,
    last: LearnerTiming,
    chart_workspace: Option<ChartWorkspace<'c>>,
    last_chart: LearnerTiming,
    total_chart_launches: u128,
    total_launches: u128,
}

impl holonics::hnn::constitution::response::realization::LocalResponseArithmetic
    for ResidentGram<'_>
{
    fn chart_norms(&mut self, blocks: &[Vec<BigInt>], gram: &[BigInt], width: usize,
        shifts: &[u32]) -> Result<Vec<BigInt>, HnnError> {
        self.chart_norm_batch(blocks,gram,width,shifts)
    }

    fn chart_products(&mut self, blocks: &[Vec<BigInt>], gram: &[BigInt], width: usize)
        -> Result<Vec<Vec<BigInt>>, HnnError> {
        self.chart_product_batch(blocks, gram, width)
    }

    fn gram(&mut self, rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        self.quadrance(rows, metric)
    }
}

impl<'c> ResidentGram<'c> {
    pub fn new(card: &'c Card) -> Self {
        Self {
            card,
            workspace: None,
            last: Default::default(),
            chart_workspace: None,
            last_chart: Default::default(),
            total_chart_launches: 0,
            total_launches: 0,
        }
    }
    pub fn last_timing(&self) -> &LearnerTiming {
        &self.last
    }
    pub fn total_launches(&self) -> u128 {
        self.total_launches
    }

    pub fn quadrance(&mut self, rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        let start = Instant::now();
        self.last = LearnerTiming {
            resident_bytes: self.workspace.as_ref().map_or(0, |w| w.resident_bytes),
            ..Default::default()
        };
        let result = self.execute(rows, metric);
        self.last.whole_ns = start.elapsed().as_nanos();
        result
    }

    fn execute(&mut self, rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        let packing = Instant::now();
        let prepared = PreparedGram::new(rows, metric);
        self.last.packing_ns = packing.elapsed().as_nanos();
        let p = prepared?;
        self.last.product_cells = p.terms.len();
        self.last.limbs_per_integer = p.limbs;
        self.last.decoder_bits = p.denominator.bits();
        if p.terms.is_empty() {
            return Ok(Rat::zero());
        }
        let shape = (p.operands.len(), p.signs.len(), p.terms.len());
        let size = p
            .terms
            .len()
            .checked_mul(p.limbs)
            .ok_or(HnnError::CountOverflow)?;
        let resident_bytes = p
            .operands
            .len()
            .checked_add(p.signs.len())
            .and_then(|n| n.checked_add(1))
            .and_then(|n| n.checked_add(size.checked_mul(2)?))
            .and_then(|n| n.checked_add(p.terms.len().checked_mul(2)?))
            .and_then(|n| n.checked_mul(std::mem::size_of::<u32>()))
            .and_then(|n| n.checked_add(p.terms.len().checked_mul(std::mem::size_of::<Term>())?))
            .ok_or(HnnError::CountOverflow)?;
        let allocation = Instant::now();
        if self.workspace.as_ref().is_none_or(|w| w.shape != shape) {
            let c = self.card;
            let dev = DeviceError::into_hnn;
            self.workspace = Some(Workspace {
                operands: c.alloc(shape.0).map_err(dev)?,
                signs: c.alloc(shape.1).map_err(dev)?,
                terms: c.alloc(shape.2).map_err(dev)?,
                values: [c.alloc(size).map_err(dev)?, c.alloc(size).map_err(dev)?],
                value_signs: [
                    c.alloc(shape.2).map_err(dev)?,
                    c.alloc(shape.2).map_err(dev)?,
                ],
                status: c.alloc(1).map_err(dev)?,
                shape,
                resident_bytes,
            });
            self.last.workspace_replaced = true;
        }
        self.last.allocation_ns = allocation.elapsed().as_nanos();
        let w = self
            .workspace
            .as_ref()
            .expect("the current exact extent is resident");
        let c = self.card;
        let dev = DeviceError::into_hnn;
        self.last.resident_bytes = w.resident_bytes;
        let upload = Instant::now();
        c.write(&w.operands, 0, &p.operands).map_err(dev)?;
        c.write(&w.signs, 0, &p.signs).map_err(dev)?;
        c.write(&w.terms, 0, &p.terms).map_err(dev)?;
        c.write(&w.status, 0, &[0]).map_err(dev)?;
        self.last.uploaded_bytes = (p.operands.len() + p.signs.len() + 1) * 4
            + p.terms.len() * std::mem::size_of::<Term>();
        self.last.upload_ns = upload.elapsed().as_nanos();
        let submission = Instant::now();
        let mut limbs = p.limbs as u32;
        let mut count = p.terms.len() as u32;
        let mut operands = w.operands.device_ptr();
        let mut signs = w.signs.device_ptr();
        let mut terms = w.terms.device_ptr();
        let mut values = w.values[0].device_ptr();
        let mut scratch = w.values[1].device_ptr();
        let mut result_signs = w.value_signs[0].device_ptr();
        let mut status = w.status.device_ptr();
        let mut args: [*mut c_void; 9] = [
            (&mut operands as *mut u64).cast(),
            (&mut signs as *mut u64).cast(),
            (&mut terms as *mut u64).cast(),
            (&mut count as *mut u32).cast(),
            (&mut limbs as *mut u32).cast(),
            (&mut values as *mut u64).cast(),
            (&mut scratch as *mut u64).cast(),
            (&mut result_signs as *mut u64).cast(),
            (&mut status as *mut u64).cast(),
        ];
        let layout = self.layout(PRODUCTS, count)?;
        c.launch(PRODUCTS, &layout, &mut args).map_err(dev)?;
        self.last.launches = 1;
        self.total_launches += 1;
        let mut current = 0;
        while count > 1 {
            let next = 1 - current;
            let mut input = w.values[current].device_ptr();
            let mut input_signs = w.value_signs[current].device_ptr();
            let mut output = w.values[next].device_ptr();
            let mut output_signs = w.value_signs[next].device_ptr();
            let layout = self.layout(REDUCE, count.div_ceil(2))?;
            c.launch(
                REDUCE,
                &layout,
                &mut [
                    (&mut input as *mut u64).cast(),
                    (&mut input_signs as *mut u64).cast(),
                    (&mut count as *mut u32).cast(),
                    (&mut limbs as *mut u32).cast(),
                    (&mut output as *mut u64).cast(),
                    (&mut output_signs as *mut u64).cast(),
                    (&mut status as *mut u64).cast(),
                ],
            )
            .map_err(dev)?;
            self.last.launches += 1;
            self.total_launches += 1;
            count = count.div_ceil(2);
            current = next;
        }
        self.last.submission_ns = submission.elapsed().as_nanos();
        // Fetch fences the complete dependent level sequence, including uploads.
        let fetch = Instant::now();
        let status = c.fetch(&w.status).map_err(dev)?[0];
        self.last.fetch_sync_ns = fetch.elapsed().as_nanos();
        if status != 0 {
            return refuse("the exact learner integer contraction overflowed its proved extent");
        }
        let digits = c.fetch_range(&w.values[current], 0, p.limbs).map_err(dev)?;
        let negative = c.fetch_range(&w.value_signs[current], 0, 1).map_err(dev)?[0] != 0;
        self.last.fetch_sync_ns = fetch.elapsed().as_nanos();
        let decode = Instant::now();
        let numerator = BigInt::new(if negative { Sign::Minus } else { Sign::Plus }, digits);
        let q = Rat::new(numerator, p.denominator);
        self.last.decode_ns = decode.elapsed().as_nanos();
        self.last.downloaded_bytes = (p.limbs + 2) * 4;
        Ok(q)
    }

    fn layout(&self, entry: &'static str, cells: u32) -> Result<Layout, HnnError> {
        let e = self.card.entry(entry).map_err(DeviceError::into_hnn)?;
        let c = self.card.census();
        let threads = c
            .warp
            .min(c.max_threads_per_block)
            .min(e.max_threads_per_block);
        if threads == 0 || cells.div_ceil(threads) > c.max_grid.x {
            return refuse("the exact learner cells fit the actual device census");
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
}

#[cfg(test)]
mod tests;
