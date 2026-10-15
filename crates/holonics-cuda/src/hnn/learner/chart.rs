//! Exact Q_e H on the native receiver's independent coarsening candidates.
//! Rounded grids, P, Delta_X and admission remain in the native chart owner.
use super::*;

const NORMS: &str = "hnn_learner_chart_norms";

const CHART: &str = "hnn_learner_chart_products";

pub(super) struct ChartWorkspace<'c> {
    operands: CardBuffer<'c, u32>,
    signs: CardBuffer<'c, u32>,
    values: CardBuffer<'c, u32>,
    scratch: CardBuffer<'c, u32>,
    value_signs: CardBuffer<'c, u32>,
    norms: CardBuffer<'c, u32>,
    shifts: CardBuffer<'c, u32>,
    status: CardBuffer<'c, u32>,
    shape: (usize, usize, usize),
    resident_bytes: usize,
}

impl ResidentGram<'_> {
    /// Whole boundary cost, including packing, transfers, synchronization and decoding.
    pub fn total_chart_launches(&self) -> u128 {
        self.total_chart_launches
    }

    pub fn last_chart_timing(&self) -> &LearnerTiming {
        &self.last_chart
    }

    pub fn chart_product_batch(
        &mut self,
        blocks: &[Vec<BigInt>],
        gram: &[BigInt],
        width: usize,
    ) -> Result<Vec<Vec<BigInt>>, HnnError> {
        let start = Instant::now();
        self.last_chart = LearnerTiming {
            resident_bytes: self
                .chart_workspace
                .as_ref()
                .map_or(0, |w| w.resident_bytes),
            ..LearnerTiming::default()
        };
        let result = self.execute_charts(blocks, gram, width, None);
        self.last_chart.whole_ns = start.elapsed().as_nanos();
        result
    }

    pub fn chart_norm_batch(
        &mut self,
        blocks: &[Vec<BigInt>],
        gram: &[BigInt],
        width: usize,
        shifts: &[u32],
    ) -> Result<Vec<BigInt>, HnnError> {
        let start = Instant::now();
        self.last_chart = LearnerTiming {
            resident_bytes: self
                .chart_workspace
                .as_ref()
                .map_or(0, |w| w.resident_bytes),
            ..LearnerTiming::default()
        };
        let result = self
            .execute_charts(blocks, gram, width, Some(shifts))
            .map(|rows| {
                rows.into_iter()
                    .map(|mut r| r.pop().unwrap_or_else(BigInt::zero))
                    .collect()
            });
        self.last_chart.whole_ns = start.elapsed().as_nanos();
        result
    }

    fn execute_charts(
        &mut self,
        blocks: &[Vec<BigInt>],
        gram: &[BigInt],
        width: usize,
        shifts: Option<&[u32]>,
    ) -> Result<Vec<Vec<BigInt>>, HnnError> {
        let packing = Instant::now();
        let extent = width.checked_mul(width).ok_or(HnnError::CountOverflow)?;
        if gram.len() != extent || blocks.iter().any(|q| q.len() != extent) {
            return refuse("complete chart products keep their native square domain");
        }
        if shifts.is_some_and(|s| s.len() != blocks.len()) {
            return refuse("each native chart has its own exact residual decoder");
        }
        if blocks.is_empty() || extent == 0 {
            return Ok(vec![Vec::new(); blocks.len()]);
        }
        let cells = blocks
            .len()
            .checked_mul(extent)
            .ok_or(HnnError::CountOverflow)?;
        let bound = blocks
            .iter()
            .flatten()
            .map(BigInt::bits)
            .max()
            .unwrap_or(0)
            .checked_add(gram.iter().map(BigInt::bits).max().unwrap_or(0))
            .and_then(|b| b.checked_add(u64::from(usize::BITS - (width - 1).leading_zeros()) + 1))
            .ok_or(HnnError::CountOverflow)?;
        let bound = bound
            .max(
                shifts
                    .and_then(|s| s.iter().max())
                    .map_or(0, |s| u64::from(*s) + 1),
            )
            .checked_add(u64::from(usize::BITS - (width - 1).leading_zeros()) + 2)
            .ok_or(HnnError::CountOverflow)?;
        let limbs =
            usize::try_from(bound.div_ceil(32).max(1)).map_err(|_| HnnError::CountOverflow)?;
        let count = cells.checked_add(extent).ok_or(HnnError::CountOverflow)?;
        let words = count.checked_mul(limbs).ok_or(HnnError::CountOverflow)?;
        let output_words = cells.checked_mul(limbs).ok_or(HnnError::CountOverflow)?;
        let norm_words = blocks
            .len()
            .checked_mul(limbs)
            .ok_or(HnnError::CountOverflow)?;
        let mut operands = vec![0; words];
        let mut signs = Vec::with_capacity(count);
        for (i, x) in blocks.iter().flatten().chain(gram).enumerate() {
            let (sign, digits) = x.to_u32_digits();
            operands[i * limbs..i * limbs + digits.len()].copy_from_slice(&digits);
            signs.push(u32::from(sign == Sign::Minus));
        }
        let mut n = u32::try_from(width).map_err(|_| HnnError::CountOverflow)?;
        let mut batches = u32::try_from(blocks.len()).map_err(|_| HnnError::CountOverflow)?;
        let mut l = u32::try_from(limbs).map_err(|_| HnnError::CountOverflow)?;
        let cell_count = u32::try_from(cells).map_err(|_| HnnError::CountOverflow)?;
        // Storage capacity may cover a smaller contemporary grid/limb extent. The
        // kernel still consumes exactly its current shape and fetches only that prefix.
        // One high-water workspace replaces repeated shape churn; no model bits/tolerance
        // or old operand values are reused. Resident capacity is reported separately.
        let held = self.chart_workspace.as_ref().map_or((0, 0, 0), |w| w.shape);
        let capacity_words = words.max(held.0);
        let capacity_count = count.max(held.1);
        let resident_bytes = capacity_words
            .checked_mul(5)
            .and_then(|w| w.checked_add(capacity_count.checked_mul(3)?))
            .and_then(|w| w.checked_add(1))
            .and_then(|w| w.checked_mul(4))
            .ok_or(HnnError::CountOverflow)?;
        self.last_chart.packing_ns = packing.elapsed().as_nanos();
        self.last_chart.product_cells = cells;
        self.last_chart.limbs_per_integer = limbs;
        let shape = (capacity_words, capacity_count, 0);
        let alloc = Instant::now();
        let c = self.card;
        let dev = DeviceError::into_hnn;
        if self
            .chart_workspace
            .as_ref()
            .is_none_or(|w| w.shape != shape)
        {
            self.chart_workspace = Some(ChartWorkspace {
                operands: c.alloc(capacity_words).map_err(dev)?,
                signs: c.alloc(capacity_count).map_err(dev)?,
                values: c.alloc(capacity_words).map_err(dev)?,
                scratch: c
                    .alloc(
                        capacity_words
                            .checked_mul(2)
                            .ok_or(HnnError::CountOverflow)?,
                    )
                    .map_err(dev)?,
                norms: c.alloc(capacity_words).map_err(dev)?,
                shifts: c.alloc(capacity_count).map_err(dev)?,
                value_signs: c.alloc(capacity_count).map_err(dev)?,
                status: c.alloc(1).map_err(dev)?,
                shape,
                resident_bytes,
            });
            self.last_chart.workspace_replaced = true;
        }
        self.last_chart.allocation_ns = alloc.elapsed().as_nanos();
        let w = self
            .chart_workspace
            .as_ref()
            .expect("complete current chart extent allocated");
        self.last_chart.resident_bytes = w.resident_bytes;
        let upload = Instant::now();
        c.write(&w.operands, 0, &operands).map_err(dev)?;
        c.write(&w.signs, 0, &signs).map_err(dev)?;
        c.write(&w.status, 0, &[0]).map_err(dev)?;
        if let Some(shifts) = shifts {
            c.write(&w.shifts, 0, shifts).map_err(dev)?;
        }
        self.last_chart.upload_ns = upload.elapsed().as_nanos();
        self.last_chart.uploaded_bytes = (words + count + 1 + shifts.map_or(0, |s| s.len())) * 4;
        let submit = Instant::now();
        let mut input = w.operands.device_ptr();
        let mut input_signs = w.signs.device_ptr();
        let mut output = w.values.device_ptr();
        let mut scratch = w.scratch.device_ptr();
        let mut out_signs = w.value_signs.device_ptr();
        let mut status = w.status.device_ptr();
        let layout = self.layout(CHART, cell_count)?;
        c.launch(
            CHART,
            &layout,
            &mut [
                (&mut input as *mut u64).cast(),
                (&mut input_signs as *mut u64).cast(),
                (&mut n as *mut u32).cast(),
                (&mut batches as *mut u32).cast(),
                (&mut l as *mut u32).cast(),
                (&mut output as *mut u64).cast(),
                (&mut scratch as *mut u64).cast(),
                (&mut out_signs as *mut u64).cast(),
                (&mut status as *mut u64).cast(),
            ],
        )
        .map_err(dev)?;
        self.last_chart.submission_ns = submit.elapsed().as_nanos();
        self.last_chart.launches = 1;
        self.total_launches += 1;
        self.total_chart_launches += 1;
        if shifts.is_some() {
            let mut shift_ptr = w.shifts.device_ptr();
            let mut norm_ptr = w.norms.device_ptr();
            let layout = self.layout(NORMS, batches)?;
            c.launch(
                NORMS,
                &layout,
                &mut [
                    (&mut output as *mut u64).cast(),
                    (&mut out_signs as *mut u64).cast(),
                    (&mut shift_ptr as *mut u64).cast(),
                    (&mut n as *mut u32).cast(),
                    (&mut batches as *mut u32).cast(),
                    (&mut l as *mut u32).cast(),
                    (&mut scratch as *mut u64).cast(),
                    (&mut norm_ptr as *mut u64).cast(),
                    (&mut status as *mut u64).cast(),
                ],
            )
            .map_err(dev)?;
            self.last_chart.launches += 1;
            self.total_launches += 1;
            self.total_chart_launches += 1;
        }
        self.last_chart.submission_ns = submit.elapsed().as_nanos();
        let fetch = Instant::now();
        let status = c.fetch(&w.status).map_err(dev)?[0];
        if status != 0 {
            return refuse("exact chart products exceeded their proved absolute-sum extent");
        }
        if shifts.is_some() {
            let digits = c.fetch_range(&w.norms, 0, norm_words).map_err(dev)?;
            self.last_chart.fetch_sync_ns = fetch.elapsed().as_nanos();
            self.last_chart.downloaded_bytes = (norm_words + 1) * 4;
            let decode = Instant::now();
            let result = digits
                .chunks_exact(limbs)
                .map(|d| vec![BigInt::new(Sign::Plus, d.to_vec())])
                .collect();
            self.last_chart.decode_ns = decode.elapsed().as_nanos();
            return Ok(result);
        }
        let digits = c.fetch_range(&w.values, 0, output_words).map_err(dev)?;
        let orientations = c.fetch_range(&w.value_signs, 0, cells).map_err(dev)?;
        self.last_chart.fetch_sync_ns = fetch.elapsed().as_nanos();
        self.last_chart.downloaded_bytes = (output_words + cells + 1) * 4;
        let decode = Instant::now();
        let mut result = vec![Vec::with_capacity(extent); blocks.len()];
        for (cell, chunk) in digits.chunks_exact(limbs).enumerate() {
            result[cell / extent].push(BigInt::new(
                if orientations[cell] != 0 {
                    Sign::Minus
                } else {
                    Sign::Plus
                },
                chunk.to_vec(),
            ));
        }
        self.last_chart.decode_ns = decode.elapsed().as_nanos();
        Ok(result)
    }
}
