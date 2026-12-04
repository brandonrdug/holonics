//! **The comparison's covector and the return through the producing operands, on the card.** The launches of the host's comparison and
//! return (`crates/engine/src/adjoint.rs`, whose first lines state the equations, the kind and the Lean and atlas owners), with the
//! carriers a batch's reverse holds (`Back`). THE_ENGINE §3 lists each kernel beside the phase it serves, and the host is the reference
//! these bits are read against (`athena parity`).

#[allow(unused_imports)]
use crate::hnn::field::*;
#[allow(unused_imports)]
use core::ffi::c_void;
#[allow(unused_imports)]
use std::time::Instant;
#[allow(unused_imports)]
use holonics_engine::field::{band_bits, landmarks_of, BlankClocks, CarryGates, Constitution, Declaration, ReadLogits, Realization, HeldRows, NearOffsets, RealizationCounters, RowCurrent, Region, Scale, TickRead, NEAR, SHARE_BITS, STATE_BITS};
#[allow(unused_imports)]
use holonics_engine::field::{level_cut, level_section, PACE_BITS};
#[allow(unused_imports)]
use holonics_engine::field::{TowerError, TowerFace, MATERIAL_BITS};
#[allow(unused_imports)]
use crate::cuda::{Dim3, Module};
#[allow(unused_imports)]
use crate::hnn::card::{Card, CardBuffer, CardError};

/// A level's reverse buffers ([`Resident::back_buffers`]).
pub(crate) struct Back<'c> {
    pub(crate) dx: Pooled<'c, i64>,
    pub(crate) dr: Pooled<'c, i64>,
    pub(crate) dc: Pooled<'c, i64>,
    pub(crate) da: Pooled<'c, i64>,
    pub(crate) db: Pooled<'c, i64>,
    /// [theory, November 11 17:25] The carry circles' covector `[t][2C]` (one slot without them): the scan's reverse writes `δγ`, and the gate's
    /// reverse writes `δq`, `δℓ` over it in place, the circles' charts' row order.
    pub(crate) dg: Pooled<'c, i64>,
    /// [the lead, November 19] The pump chart's covector `δp` `[t][2C]`, none where the circles are not pumped (`Declaration::pump`).
    pub(crate) dpump: Option<Pooled<'c, i64>>,
    /// [realization; theory, November 16 05:40Z; the lead, November 21] The circles' pair part `h = conj(a) δp` `[t][2C]` (one slot without them),
    /// formed off the chain by `field_pair_scan_pre` on 64 bits through `fit64` and read by the scan's reverse, where it meets the chain's sum.
    pub(crate) dh: Pooled<'c, i64>,
    /// [theory, November 12; the triad record §4] The triads' covectors (none without them): the products' `δc^T = W_Tᵀ δx` `[t][2J]`, and the legs'
    /// `δα`, `δβ`, `δγ` `[t][6J]` in the chart's row order.
    pub(crate) dct: Option<Pooled<'c, i64>>,
    pub(crate) dabg: Option<Pooled<'c, i64>>,
    pub(crate) ra: Pooled<'c, i64>,
    pub(crate) rb: Pooled<'c, i64>,
    pub(crate) dmid: Pooled<'c, i64>,
    pub(crate) dy: Pooled<'c, i64>,
    pub(crate) dyh: Pooled<'c, i64>,
    pub(crate) dq: Pooled<'c, i64>,
    pub(crate) dv: Pooled<'c, i64>,
    pub(crate) dp: Pooled<'c, i64>,
    pub(crate) ds: Pooled<'c, i64>,
    /// Read through `words.dpb`; held here for its memory.
    pub(crate) _dpb: Pooled<'c, i128>,
    pub(crate) cv: Pooled<'c, i128>,
    pub(crate) cw: Pooled<'c, i128>,
    pub(crate) dm: Pooled<'c, i128>,
    pub(crate) gtau: Pooled<'c, i128>,
    pub(crate) gsig: Pooled<'c, i128>,
    /// Read through `words.cds`; held here for its memory.
    pub(crate) _cds: Pooled<'c, i64>,
    pub(crate) pr_back: Pooled<'c, i64>,
    /// [the lead, November 21] The friction's gate's row covectors `[t][H]` (`words.dfgate`), none where the field has no gate.
    pub(crate) dfgate: Option<Pooled<'c, i64>>,
}

impl<'c> Resident<'c> {

    pub(crate) fn ratio_adjoint(&self, words: &mut Words, read: u64, scale: u64, cov: u64, base: u64, dst: u64, only_unresolved: bool) -> Result<()> {
        let (mut read, mut scale, mut cov, mut base, mut dst, mut u) = (read, scale, cov, base, dst, u32::from(only_unresolved));
        self.launch("field_ratio_adjoint", Self::warps(words.t as u64), THREADS, &mut [arg(words), arg(&mut read), arg(&mut scale), arg(&mut cov), arg(&mut base), arg(&mut dst), arg(&mut u)])
    }

    /// One tick's reverse on the card (the host's `Constitution::tick_return`): `b.dx`, the covector of the tick's output faces,
    /// carried back to the covector of its input faces, the level's material covector added into `g`.
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn tick_back(&self, field: &Constitution, words: &mut Words, tick: &Tick<'c>, at: usize, g: &CardBuffer<'c, i128>, b: &Back<'c>, dm: u64, sites: usize, readings: bool, heard_rows: &[(usize, u64)]) -> Result<()> {
        let card = self.card;
        let d = field.declaration;
        let (dw, m, n, f, heads) = (d.width, d.complex(), d.modes, d.contacts, d.heads);
        let (m2, span) = (2 * m, 2 * n);
        let regions = words.r as usize;
        let rows = sites + regions;
        let paced = d.paced_heads();
        let Back { dx, dr, dc, da, db, dg, dpump, dh, dct, dabg, ra, rb, dmid, dy, dyh, dq, dv, dp, ds, cv, cw, pr_back, dfgate, .. } = b;
        // [the lead, November 21] The gate's row covectors start at zero a tick: a row the rows' kernel skips returns none.
        if let Some(df) = dfgate.as_ref() {
            words.dfgate = df.device_ptr();
            card.zero_octets(df, 0, 8 * sites * heads).map_err(device)?;
        }
        words.qf = tick.qf.device_ptr();
        words.qf32 = tick.qf32.device_ptr();
        words.pq = tick.pq.device_ptr();
        words.pq32 = tick.pq32.device_ptr();
        words.pscale = tick.pscale.device_ptr();
        words.vf = tick.vf.device_ptr();
        words.cls = tick.cls.device_ptr();
        words.class_off = tick.class_off.device_ptr();
        words.members = tick.members.device_ptr();
        words.pn = tick.pn.device_ptr();
        words.pcls = tick.pcls.device_ptr();
        words.poff = tick.poff.device_ptr();
        words.pmem = tick.pmem.device_ptr();
        words.e = tick.e.device_ptr();
        words.sb = tick.sb.device_ptr();
        words.qkv = tick.qkv.device_ptr();
        words.amin = tick.amin.device_ptr();
        words.sw = tick.sw.device_ptr();
        words.sv = tick.sv.device_ptr();
        words.sc = tick.sc.device_ptr();
        words.ce = tick.ce.device_ptr();
        words.pa = tick.pa.device_ptr();
        words.pg = tick.pg.device_ptr();
        words.pgam = tick.pgam.device_ptr();
        words.pqm = tick.pqm.device_ptr();
        words.pkb = tick.pkb.device_ptr();
        words.pb = tick.pb.device_ptr();
        words.pc = tick.pc.device_ptr();
        set_triads(words, tick);
        // The pair contact: x_out = x_mid + W_c c + b_c.
        self.outer_biased(words, g, words.w, words.w_bias, dw, f, dx.device_ptr(), dw, tick.pc.device_ptr(), f, true, false)?;
        self.transposed(words, words.w, dw, f, dx.device_ptr(), dw, dc.device_ptr(), false, false)?;
        // [definition; theory, November 12; the triad record §4] The triads' reverse, by the product rule through the producing operands: `W_T`'s
        // covector `Σ_t δx_t c^T_tᵀ`, the products' covector `δc^T = W_Tᵀ δx` a site, then the legs' covectors `δα`, `δβ`, `δγ` (`field_triad_back`), each
        // slot written by the one place that read it. Their chart's outer sums and transposed read follow the plain contacts' and the circles' below.
        let triads = d.triads;
        let (dctp, dabgp) = (held_at(dct), held_at(dabg));
        if triads > 0 {
            self.outer(words, g, words.wtr, dw, 2 * triads, dx.device_ptr(), dw, words.pct, 2 * triads, true, false)?;
            self.transposed(words, words.wtr, dw, 2 * triads, dx.device_ptr(), dw, dctp, false, false)?;
            let (mut dctp, mut dabgp) = (dctp, dabgp);
            self.launch("field_triad_back", Self::cells((sites * triads) as u64), THREADS, &mut [arg(words), arg(&mut dctp), arg(&mut dabgp)])?;
        }
        let (mut dcp, mut dap, mut dbp) = (dc.device_ptr(), da.device_ptr(), db.device_ptr());
        let (plain, circles) = (d.carry_first(), d.carry);
        if plain > 0 {
            self.launch("field_pair_back", Self::cells((sites * plain) as u64), THREADS, &mut [arg(words), arg(&mut dcp), arg(&mut dap), arg(&mut dbp)])?;
        }
        if circles > 0 {
            // [theory, November 11 17:25 and November 12 (G98)] The circles' reverse: the same (region, circle) jobs in the opposite strand order, with the
            // forward's `γ`, coupled drive and `Q` operand, writing `δγ` and `u` a site and circle; then `δq`, `δℓ` and the drive's `δb = κ u` off the chain
            // on the pair's grid, the divisions out of the chain.
            // [realization; theory, November 16 05:40Z] The chain's terms that read no `u` first, on the pair's grid (`h` and `δa`); the chain then
            // carries `u` alone, and the gate's reverse forms `δγ` from it.
            let mut dhp = dh.device_ptr();
            self.launch("field_pair_scan_pre", Self::cells((sites * circles) as u64), THREADS, &mut [arg(words), arg(&mut dcp), arg(&mut dap), arg(&mut dhp)])?;
            // [the lead, December 1] The chart read the last tick's charges at the open places: its covector of them joins the pair's part there.
            if let (Some(fc), true) = (*self.facet.borrow(), field.chart.is_some()) {
                if at == fc.last && fc.g != 0 {
                    let (mut b, mut j, mut wp, mut gp, mut dhp2, mut pp, mut cbp) = (fc.b, fc.j, fc.w, fc.g, dh.device_ptr(), fc.periods, fc.cb);
                    self.launch("field_chart_dq", Self::cells((sites * fc.b as usize) as u64), THREADS, &mut [arg(words), arg(&mut b), arg(&mut j), arg(&mut wp), arg(&mut gp), arg(&mut dhp2), arg(&mut pp), arg(&mut cbp)])?;
                    // [the lead, December 1] the balance's difference, negated, one period back
                    if fc.periods != 0 {
                        let (mut b2, mut j2, mut gp2, mut dhp3, mut pp2, mut cbp2) = (fc.b, fc.j, fc.g, dh.device_ptr(), fc.periods, fc.cb);
                        self.launch("field_chart_dq_back", Self::cells((sites * fc.b as usize) as u64), THREADS, &mut [arg(words), arg(&mut b2), arg(&mut j2), arg(&mut gp2), arg(&mut dhp3), arg(&mut pp2), arg(&mut cbp2)])?;
                    }
                }
            }
            self.launch("field_pair_scan_back", Self::cells((words.r as usize * circles) as u64), THREADS, &mut [arg(words), arg(&mut dhp), arg(&mut dbp)])?;
            let (mut dgp, mut dbp, mut dpp) = (dg.device_ptr(), db.device_ptr(), held_at(dpump));
            self.launch("field_pair_gate_back", Self::cells((sites * circles) as u64), THREADS, &mut [arg(words), arg(&mut dgp), arg(&mut dbp), arg(&mut dpp)])?;
            // [the lead, December 1] The facets drove the chart's circles: their drive's covector returns to both of the chart's sides.
            if let (Some(fc), true) = (*self.facet.borrow(), field.chart.is_some()) {
                let entries = (2 * fc.b * fc.j) as u64 + (field.declaration.alphabet as u64) * fc.j as u64;
                let (mut b, mut j, mut xp, mut wp, mut dbp2, mut dwp, mut dcp2) = (fc.b, fc.j, fc.chi, fc.w, db.device_ptr(), fc.dw, fc.dchi);
                self.launch("field_facet_drive_back", Self::warps(entries), THREADS, &mut [arg(words), arg(&mut b), arg(&mut j), arg(&mut xp), arg(&mut wp), arg(&mut dbp2), arg(&mut dwp), arg(&mut dcp2)])?;
            }
        }
        self.outer_biased(words, g, words.wa, words.a_bias, f, dw, da.device_ptr(), f, tick.read2.device_ptr(), dw, false, false)?;
        self.outer_biased(words, g, words.wb, words.b_bias, f, dw, db.device_ptr(), f, tick.read2.device_ptr(), dw, false, false)?;
        if circles > 0 {
            self.outer_biased(words, g, words.wg, words.wgb, 2 * circles, dw, dg.device_ptr(), 2 * circles, tick.read2.device_ptr(), dw, false, false)?;
            // [the lead, November 19] The pump's chart: `Σ_t δp(t) r̂(t)ᵀ` into `P`, and `Σ_t δp(t)` into its bias.
            if let Some(du) = dpump {
                self.outer_biased(words, g, words.wp, words.wpb, 2 * circles, dw, du.device_ptr(), 2 * circles, tick.read2.device_ptr(), dw, false, false)?;
            }
        }
        if triads > 0 {
            // The triads' chart: `Σ_t δabg(t) r̂(t)ᵀ` into `A`, `B` and `G`, and `Σ_t δabg(t)` into their biases.
            self.outer_biased(words, g, words.wt, words.wtb, 6 * triads, dw, dabgp, 6 * triads, tick.read2.device_ptr(), dw, false, false)?;
        }
        self.transposed(words, words.wa, f, dw, da.device_ptr(), f, ra.device_ptr(), false, false)?;
        self.transposed(words, words.wb, f, dw, db.device_ptr(), f, rb.device_ptr(), false, false)?;
        if circles > 0 {
            self.transposed(words, words.wg, 2 * circles, dw, dg.device_ptr(), 2 * circles, rb.device_ptr(), true, false)?;
            // [the lead, November 19] So does the pump's chart, accumulated into the same slot.
            if let Some(du) = dpump {
                self.transposed(words, words.wp, 2 * circles, dw, du.device_ptr(), 2 * circles, rb.device_ptr(), true, false)?;
            }
        }
        if triads > 0 {
            // The triads' chart reads the pair chart as `a`, `b` and the circles' do, so its transposed product joins the read's covector.
            self.transposed(words, words.wt, 6 * triads, dw, dabgp, 6 * triads, rb.device_ptr(), true, false)?;
        }
        let (mut rap, mut rbp, mut cells) = (ra.device_ptr(), rb.device_ptr(), (sites * dw) as u64);
        self.launch("field_add", Self::cells(cells), THREADS, &mut [arg(words), arg(&mut rap), arg(&mut rbp), arg(&mut cells)])?;
        self.ratio_adjoint(words, tick.read2.device_ptr(), tick.scale2.device_ptr(), rb.device_ptr(), dx.device_ptr(), dmid.device_ptr(), false)?;
        // The current: x_mid = x_in + O y + b_o.
        self.outer_biased(words, g, words.out, words.out_bias, dw, m2, dmid.device_ptr(), dw, tick.y.device_ptr(), m2, true, false)?;
        self.transposed(words, words.out, dw, m2, dmid.device_ptr(), dw, dy.device_ptr(), false, false)?;
        // The weights and the contact over each site's support, head by head: the rows' return
        // first, then the columns', which adds the word's second role into the same slots.
        let (mut dyp, mut dyhp) = (dy.device_ptr(), dyh.device_ptr());
        self.launch("field_current_back", Self::cells((heads * sites * n) as u64), THREADS, &mut [arg(words), arg(&mut dyp), arg(&mut dyhp)])?;
        // [measurement; November 15, the contact's widths, §9 of the engine record] The return's covector by head `δỹ` `[h][t][span]`, read by
        // the rows' and the columns' pair sums before any narrow form is built on it.
        #[cfg(feature = "ruler-bits")]
        self.bits_words(dyh.device_ptr(), 0, heads * sites * span, 30, at)?;
        // The current's covector of this tick, where the held rows' currents are read (§16.21).
        if let Some(cov) = self.row_cov.borrow_mut().as_mut().filter(|_| readings) {
            cov[at] = self.timed(Kind::Copy, || self.card.fetch_range(&dyh, 0, heads * sites * span)).map_err(device)?;
        }
        if paced > 0 {
            let (mut dyp, mut yp) = (dy.device_ptr(), tick.y.device_ptr());
            self.launch("field_pace_current_back", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words), arg(&mut dyp), arg(&mut yp)])?;
        }
        card.zero_octets(&dp, 0, 8 * sites * m2).map_err(device)?;
        // The tick's clock's phases and skins and its pairs' skins, formed again for its return (the forward's stores hold a later tick's): the crowd
        // edges and the moments' return read the clock's.
        self.clock_fill(field, words, sites)?;
        self.skin_fill(field, words, sites)?;
        if let Some(profile) = &self.profile {
            let mut p = profile.borrow_mut();
            if p.head_kinds.len() < heads {
                p.head_kinds = (0..heads).map(|h| if !d.carries_moment(h) { "still" } else if d.is_depth(h) { "depth" } else { "paced" }).collect();
            }
        }
        for h in 0..heads {
            self.head.set(Some(h as u32));
            // The crowds' difference arrays start empty a head (§14.10).
            card.zero_octets(&cv, 0, 16 * rows * span).map_err(device)?;
            card.zero_octets(&cw, 0, 16 * rows * span).map_err(device)?;
            let (mut hh, mut dyhp, mut dsp, mut dqp) = (h as u32, dyh.device_ptr(), ds.device_ptr(), dq.device_ptr());
            // [measurement; theory, November 12, P53 item 1 (G120)] The ruler build alone: the rows' memory without their arithmetic, immediately
            // before the entry, its stores and atomics into scratch arrays of the layouts the entry writes, so the state's bytes are the law's.
            #[cfg(feature = "ruler-rows-reads")]
            {
                let pairs = words.pairs as usize;
                let scratch64 = |len: usize| self.timed(Kind::Alloc, || self.take::<i64>(len.max(1))).map_err(device);
                let scratch128 = |len: usize| self.timed(Kind::Alloc, || self.take::<i128>(len.max(1))).map_err(device);
                let (ds_s, dq_s, dp_s) = (scratch64(pairs)?, scratch64(sites * m2)?, scratch64(sites * m2)?);
                let (dpb_s, cds_s) = (scratch128(pairs)?, scratch64(heads * sites * words.slots as usize)?);
                let (cw_s, cv_s, gcov_s) = (scratch128(rows * span)?, scratch128(rows * span)?, scratch128(field.layout().len)?);
                let (mut dsp_s, mut dqp_s, mut dpp_s, mut dpbp_s) = (ds_s.device_ptr(), dq_s.device_ptr(), dp_s.device_ptr(), dpb_s.device_ptr());
                let (mut cdsp_s, mut cwp_s, mut cvp_s, mut gcp_s) = (cds_s.device_ptr(), cw_s.device_ptr(), cv_s.device_ptr(), gcov_s.device_ptr());
                self.launch(
                    "field_yard_rows",
                    Self::rows_grid(sites as u64, REV_ROWS),
                    (REV_ROWS * 32) as u32,
                    &mut [arg(words), arg(&mut hh), arg(&mut dyhp), arg(&mut dsp_s), arg(&mut dqp_s), arg(&mut dpp_s), arg(&mut dpbp_s), arg(&mut cdsp_s), arg(&mut cwp_s), arg(&mut cvp_s), arg(&mut gcp_s)],
                )?;
            }
            // [realization; November 16] Pass B's staged words: a half-chunk of 16 pairs' words of 32 bits a warp (`rows_words`).
            let rows_words = (REV_ROWS as u32) * 16 * (words.span as u32) * 4;
            // [the lead, November 30] The heard rows' covector at this tick and head's open rows (`field_heard_back_dpi`), null elsewhere.
            let mut hdp = heard_rows.iter().find(|&&(hk, _)| hk == h).map_or(0u64, |&(_, p)| p);
            self.launch_grid("field_contact_rows", crate::cuda::Dim3 { x: Self::rows_grid(sites as u64, REV_ROWS), y: 1, z: 1 }, (REV_ROWS * 32) as u32, rows_words, &mut [arg(words), arg(&mut hh), arg(&mut dyhp), arg(&mut dsp), arg(&mut dqp), arg(&mut hdp)])?;
            #[cfg(feature = "ruler-bits")]
            {
                self.bits_pairs(words, h, 2, 0, ds.device_ptr(), 3, at, sites)?;
                self.bits_pairs(words, h, 3, 0, words.dpb, 4, at, sites)?;
            }
            if d.carries_moment(h) && !d.is_depth(h) {
                // The head's skins return to its variation (§16), from the pairs' and crowds' covectors just formed.
                let (mut hh, mut dyhp, mut dsp) = (h as u32, dyh.device_ptr(), ds.device_ptr());
                self.launch("field_pace_skin_back", Self::rows_grid(sites as u64, CONTACT_ROWS), (CONTACT_ROWS * 32) as u32, &mut [arg(words), arg(&mut hh), arg(&mut dyhp), arg(&mut dsp)])?;
            }
            let (mut hh, mut dyhp, mut dsp, mut dqp, mut dvp) = (h as u32, dyh.device_ptr(), ds.device_ptr(), dq.device_ptr(), dv.device_ptr());
            self.launch("field_contact_columns", Self::rows_grid(sites as u64, CONTACT_ROWS), (CONTACT_ROWS * 32) as u32, &mut [arg(words), arg(&mut hh), arg(&mut dyhp), arg(&mut dsp), arg(&mut dqp), arg(&mut dvp)])?;
            let (mut hh, mut dqp, mut dvp) = (h as u32, dq.device_ptr(), dv.device_ptr());
            self.launch("field_spread", (regions as u32).clamp(1, 65_535), SPREAD_THREADS, &mut [arg(words), arg(&mut hh), arg(&mut dqp), arg(&mut dvp)])?;
        }
        self.head.set(None);
        let (mut qs, mut dqp) = (tick.qscale.device_ptr(), dq.device_ptr());
        self.launch("field_unit_back", Self::warps((heads * sites) as u64), THREADS, &mut [arg(words), arg(&mut qs), arg(&mut dqp)])?;
        // The probe's return through its own power, alike (§16.19).
        let (mut ps, mut dpp) = (tick.pscale.device_ptr(), dp.device_ptr());
        self.launch("field_unit_back_probe", Self::warps((heads * sites) as u64), THREADS, &mut [arg(words), arg(&mut ps), arg(&mut dpp)])?;
        for chart in [&dq, &dv, &dp] {
            let mut cp = chart.device_ptr();
            self.launch("field_unframe", Self::cells((sites * m) as u64), THREADS, &mut [arg(words), arg(&mut cp)])?;
        }
        if paced > 0 {
            // The frames' return to the clocks (§16): the unframed word and value of the tick, its probe read again.
            self.affine("field_affine_x32", words, words.probe, words.probe_bias, words.rprobe, m2, dw, tick.read.device_ptr(), dw, pr_back.device_ptr(), m2, 0, false)?;
            let mut prb = pr_back.device_ptr();
            self.launch("field_moment_add_probe", Self::cells((sites * m2) as u64), THREADS, &mut [arg(words), arg(&mut prb)])?;
            let (mut dqp, mut dvp, mut dpp, mut qkvp, mut prp) = (dq.device_ptr(), dv.device_ptr(), dp.device_ptr(), tick.qkv.device_ptr(), pr_back.device_ptr());
            self.launch("field_pace_frame_back", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words), arg(&mut dqp), arg(&mut dvp), arg(&mut dpp), arg(&mut qkvp), arg(&mut prp)])?;
        }
        // The values' and the probes' covectors, summed over the ticks, for the moments (§15.1, §16.20).
        for chart in [&dv, &dp] {
            let (mut cp, mut dmp) = (chart.device_ptr(), dm);
            self.launch("field_moment_accumulate", Self::cells((sites * m2) as u64), THREADS, &mut [arg(words), arg(&mut cp), arg(&mut dmp)])?;
        }
        card.zero_octets(&dr, 0, 8 * sites * dw).map_err(device)?;
        for (weight, bias, chart) in [(words.q, words.q_bias, &dq), (words.v, words.v_bias, &dv), (words.probe, words.probe_bias, &dp)] {
            self.outer_biased(words, g, weight, bias, m2, dw, chart.device_ptr(), m2, tick.read.device_ptr(), dw, false, false)?;
            self.transposed(words, weight, m2, dw, chart.device_ptr(), m2, dr.device_ptr(), true, false)?;
        }
        // [the lead, November 21] The friction's gate, a chart of the read with one output a head: `Σ_t δψ(t) r̂(t)ᵀ` into `a`, and `aᵀ δψ(t)` into
        // the read's covector ([`holonics_engine::field::Declaration::friction_gate`]).
        if let Some(df) = dfgate.as_ref() {
            self.outer_biased(words, g, words.gate_at, u64::MAX, heads, dw, df.device_ptr(), heads, tick.read.device_ptr(), dw, false, false)?;
            self.transposed(words, words.gate_at, heads, dw, df.device_ptr(), heads, dr.device_ptr(), true, false)?;
        }
        self.ratio_adjoint(words, tick.read.device_ptr(), tick.scale.device_ptr(), dr.device_ptr(), dmid.device_ptr(), dx.device_ptr(), false)?;
        Ok(())
    }

    /// The reverse's per-site and per-pair buffers of one level, the words pointed at those the kernels read.
    pub(crate) fn back_buffers(&self, field: &Constitution, words: &mut Words, sites: usize, pairs: usize, early_clocks: Option<(Pooled<'c, i128>, Pooled<'c, i128>)>) -> Result<Back<'c>> {
        let d = field.declaration;
        let (dw, m, n, f, heads) = (d.width, d.complex(), d.modes, d.contacts, d.heads);
        let (m2, span) = (2 * m, 2 * n);
        let alloc64 = |len: usize| self.timed(Kind::Alloc, || self.take::<i64>(len.max(1))).map_err(device);
        let dx = alloc64(sites * dw)?;
        let dr = alloc64(sites * dw)?;
        let dc = alloc64(sites * f)?;
        let da = alloc64(sites * f)?;
        let db = alloc64(sites * f)?;
        let dg = alloc64(if d.carry > 0 { sites * 2 * d.carry } else { 1 })?;
        let dh = self.timed(Kind::Alloc, || self.take::<i64>(if d.carry > 0 { sites * 2 * d.carry } else { 1 })).map_err(device)?;
        // [the lead, November 19] The pump chart's covector `δp` `[t][2C]`, none where the circles are not pumped.
        let dpump = if d.pump { Some(alloc64(sites * 2 * d.carry)?) } else { None };
        // [theory, November 12; the triad record §4] The triads' covectors, `δc^T` `[t][2J]` and `δabg` `[t][6J]`, none without triads.
        let triad = |rows: usize| if d.triads > 0 { alloc64(sites * rows * d.triads).map(Some) } else { Ok(None) };
        let (dct, dabg) = (triad(2)?, triad(6)?);
        let ra = alloc64(sites * dw)?;
        let rb = alloc64(sites * dw)?;
        let dmid = alloc64(sites * dw)?;
        let dy = alloc64(sites * m2)?;
        let dyh = alloc64(heads * sites * span)?;
        let dq = alloc64(sites * m2)?;
        let dv = alloc64(sites * m2)?;
        // The probe role, its own chart's covector (§16.19).
        let dp = alloc64(sites * m2)?;
        words.dp = dp.device_ptr();
        // The contact's covector a pair, `|δs| < 2^dsbits` with `dsbits ≤ 63` (refused past it).
        let ds = self.timed(Kind::Alloc, || self.take::<i64>(pairs.max(1))).map_err(device)?;
        // The pair covectors `⟨δỹ_i, D ṽ_j⟩` the rows compute once for both passes, on 128 bits.
        let dpb = self.timed(Kind::Alloc, || self.take::<i128>(pairs.max(1))).map_err(device)?;
        words.dpb = dpb.device_ptr();
        // The crowds' difference arrays over the places `[site + region][span]`, for the values and for
        // the word (§14.10).
        let regions = words.r as usize;
        let rows = sites + regions;
        let cv = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((rows * span).max(1))).map_err(device)?;
        let cw = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((rows * span).max(1))).map_err(device)?;
        words.cv = cv.device_ptr();
        words.cw = cw.device_ptr();
        // The values' covector at the moment modes, summed over the ticks (§15.1).
        let dm = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((sites * m2).max(1))).map_err(device)?;
        // The clocks' covectors `[p][t]` (§16), the crowds' contact covectors the skins' return reads, and the probe
        // chart's unframed read a tick (the frames' return turns it).
        let paced = d.paced_heads();
        // [realization; G144] Where the opening was compared, the base clock's two covectors were taken zeroed at the end of its forward and hold its
        // return; they are the pass's own.
        let (gtau, gsig) = match early_clocks {
            Some(clocks) => clocks,
            None => (self.timed(Kind::Alloc, || self.take_zeroed::<i128>((paced * sites).max(1))).map_err(device)?, self.timed(Kind::Alloc, || self.take_zeroed::<i128>((paced * sites).max(1))).map_err(device)?),
        };
        let cds = self.timed(Kind::Alloc, || self.take_zeroed::<i64>((heads * sites * words.slots as usize).max(1))).map_err(device)?;
        let pr_back = alloc64(sites * m2)?;
        // [the lead, November 21] The friction's gate's row covectors `[t][H]`, none where the field has no gate.
        let dfgate = if d.friction_gate { Some(alloc64(sites * heads)?) } else { None };
        words.dfgate = dfgate.as_ref().map_or(0, |b| b.device_ptr());
        words.gtau = gtau.device_ptr();
        words.gsig = gsig.device_ptr();
        words.cds = cds.device_ptr();
        Ok(Back { dx, dr, dc, da, db, dg, dpump, dh, dct, dabg, ra, rb, dmid, dy, dyh, dq, dv, dp, ds, _dpb: dpb, cv, cw, dm, gtau, gsig, _cds: cds, pr_back, dfgate })
    }

    /// [the lead, December 2] **The fovea's kinds' covector summed and returned** (`dbk` `[t][K]`): each kind's slopes and bias summed over
    /// the sites (`field_fovea_kinds_sum`, the question's slopes beside her read's at width `sw`), her read's covector through the slopes
    /// (`field_fovea_kinds_dr` into `drp`), and the sums fetched into the weighing's and the prior's covectors, summed over a run's batches.
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    fn fovea_kinds_finish(&self, words: &mut Words, dbk: &Pooled<'c, i128>, fread: &CardBuffer<'c, i32>, qbp: u64, wup: u64, kk: u32, sw: u32, drp: u64, sites: usize, dw: usize, field_centres: usize, edge: Option<usize>, units: Option<usize>) -> Result<()> {
        let (k, swu) = (kk as usize, sw as usize);
        let sums = self.timed(Kind::Alloc, || self.take::<i128>(k * (swu + 1))).map_err(device)?;
        let (mut dbp2, mut rp2, mut kq2, mut sp2, mut sw2, mut qb2) = (dbk.device_ptr(), fread.device_ptr(), kk, sums.device_ptr(), sw, qbp);
        self.launch("field_fovea_kinds_sum", kk, THREADS, &mut [arg(words), arg(&mut dbp2), arg(&mut rp2), arg(&mut kq2), arg(&mut sp2), arg(&mut sw2), arg(&mut qb2)])?;
        let (mut dbp3, mut wup3, mut kq3, mut drp3, mut sw3) = (dbk.device_ptr(), wup, kk, drp, sw);
        self.launch("field_fovea_kinds_dr", Self::cells((sites * dw) as u64), THREADS, &mut [arg(words), arg(&mut dbp3), arg(&mut wup3), arg(&mut kq3), arg(&mut drp3), arg(&mut sw3)])?;
        let got = self.timed(Kind::Copy, || self.card.fetch_range(&sums, 0, k * (swu + 1))).map_err(device)?;
        // the slopes `[K][SW]` then the held lags' and the mirrors' biases; each centre's sum is its log-weight's
        let mut weigh: Vec<i128> = (0..k).flat_map(|kq| got[kq * (swu + 1)..kq * (swu + 1) + swu].to_vec()).collect();
        weigh.extend([got[swu], got[(swu + 1) + swu]]);
        // [the lead, December 2, the formal thread's G53] the run from the head edge's bias, the weighing's third
        if let Some(e) = edge.filter(|&e| e < k) {
            weigh.push(got[e * (swu + 1) + swu]);
        }
        // [the formal thread's E1] and each unit kind's bias after it
        if let Some(ub) = units {
            weigh.extend((ub..k).map(|kq| got[kq * (swu + 1) + swu]));
        }
        // (the close, the last kind where the acts' edges stand, has no prior: its bias column is dropped)
        let centres = field_centres.min(k.saturating_sub(2));
        let prior: Vec<i128> = (2..2 + centres).map(|kq| got[kq * (swu + 1) + swu]).collect();
        for (cell, back) in [(&self.weigh_cov, weigh), (&self.prior_cov, prior)] {
            let mut held = cell.borrow_mut();
            match held.as_mut() {
                Some(sum) => {
                    for (s, v) in sum.iter_mut().zip(back) {
                        *s += v;
                    }
                }
                None => *held = Some(back),
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn reverse(&self, field: &Constitution, words: &mut Words, ticks: &[Tick<'c>], (clocks, base_clock): (&[Option<CardClock<'c>>], [u64; 7]), g: &CardBuffer<'c, i128>, fread: &CardBuffer<'c, i32>, fscale: &CardBuffer<'c, i128>, lift: &CardBuffer<'c, i64>, masses: &CardBuffer<'c, u64>, totals: &CardBuffer<'c, i128>, classes: &[u32], unresolved: &[u8], site_pos: &[u32], mix_off: &[u32], mix_class: &[u32], mix_share: &[u32], site_weight: &[(u64, u64)], ported: &(Vec<u32>, Vec<i64>), sites: usize, pairs: usize, mut tower: Option<(&mut TowerRun<'c>, &TowerBatch<'c>)>, early_clocks: Option<(Pooled<'c, i128>, Pooled<'c, i128>)>, loud: Option<(&CardBuffer<'c, i128>, &CardBuffer<'c, i64>, &CardBuffer<'c, i64>)>, heard: Option<(u64, u64, u64, u64, u64)>, woven: Option<(u64, u64, &[(usize, usize)])>, chart: Option<(u64, u64, u32, u32, u32, u64)>, fovea: Option<(u64, u64, u64, u64, (u64, u64, u64, u32), (u64, u64, u32), (u64, u64, u64, u64, u64, u64, u32, u64), (u64, u32, u64, u64))>) -> Result<()> {
        let d = field.declaration;
        let (dw, m, a) = (d.width, d.complex(), d.alphabet);
        let m2 = 2 * m;
        let alloc64 = |len: usize| self.timed(Kind::Alloc, || self.take::<i64>(len.max(1))).map_err(device);
        let dz = alloc64(sites * a)?;
        // The kernels read the other pass buffers through `words`' pointers; `back` holds their memory until the reverse ends.
        let back = self.back_buffers(field, words, sites, pairs, early_clocks)?;
        let Back { dx, dr, dq, dm, gtau, gsig, .. } = &back;
        let regions = words.r as usize;
        let paced = d.paced_heads();
        // The face. [the lead, November 30] Where the heard shares joined her face (`HeardJoin::Shares`), her covector is formed from her own
        // face (kept beside the joined one at the forward) and scaled by her share of the joined mass below.
        let shares = heard.filter(|&(_, _, _, own_m, _)| own_m != 0);
        // [the lead, December 2] under the meet her covector is the meet's own, scaled below by her weight (`field_meet_scale`)
        let meet_ab = fovea.map_or(0, |f| (f.7).2);
        // [the lead, December 2] under the switched series her covector is the joined residual at full weight
        let switch_rho = fovea.map_or(0, |f| (f.7).3);
        // [the lead, December 2, the formal thread's G28] the kinds' question: the head's mean read after the whole's where the kinds read it
        let kinds_q = |qbp: u64| -> u64 { qbp + if field.fovea.as_ref().is_some_and(|f| f.asked && f.head) { (sites * field.declaration.width * std::mem::size_of::<i32>()) as u64 } else { 0 } };
        let (mut mp, mut tp, mut dzp) = match shares {
            Some((_, _, _, own_m, own_t)) if meet_ab == 0 && switch_rho == 0 => (own_m, own_t, dz.device_ptr()),
            _ => (masses.device_ptr(), totals.device_ptr(), dz.device_ptr()),
        };
        self.launch("field_face_covector", Self::cells((sites * a) as u64), THREADS, &mut [arg(words), arg(&mut mp), arg(&mut tp), arg(&mut dzp)])?;
        // [the lead, December 3, the host's `Vote::returned` and `WalkerRows::returned`] Under the walkers' vote: at each compared site whose
        // vote stood her logits take `(1 − β) p + β m − [u = x]` in place of the joined face's covector (`field_vote_back`, before the
        // weighing, which zeros a region's first open place and an uncompared one as the host's loop leaves them out), and the walkers' rows
        // take the switch's and the shares' covectors at their own place on the host, from the scan the forward kept.
        let voting = field.walkers.is_some() && field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea);
        if let (true, Some((bins, _, _, own_m, own_t))) = (voting, shares) {
            let kept = self.walk_kept.borrow_mut().take().ok_or(TowerError::Refused("the walkers' reverse with no walk kept"))?;
            let walkers = field.walkers.as_ref().ok_or(TowerError::Refused("walkers"))?;
            let dsw = alloc64(sites)?;
            let stood = self.timed(Kind::Alloc, || self.take::<u32>(sites.max(1))).map_err(device)?;
            let by_share = alloc64(kept.entries)?;
            let (mut omp, mut otp, mut bp, mut rp, mut dzv, mut dsp, mut stp) = (own_m, own_t, bins, kept.rho, dz.device_ptr(), dsw.device_ptr(), stood.device_ptr());
            let (mut lp, mut lop, mut np, mut ofp, mut bsp) = (kept.lists.device_ptr(), kept.lo.device_ptr(), kept.n.device_ptr(), kept.off.device_ptr(), by_share.device_ptr());
            self.launch("field_vote_back", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut omp), arg(&mut otp), arg(&mut bp), arg(&mut rp), arg(&mut dzv), arg(&mut dsp), arg(&mut stp), arg(&mut lp), arg(&mut lop), arg(&mut np), arg(&mut ofp), arg(&mut bsp)])?;
            let dsw_h = self.timed(Kind::Copy, || self.card.fetch_range(&dsw, 0, sites)).map_err(device)?;
            let stood_h = self.timed(Kind::Copy, || self.card.fetch_range(&stood, 0, sites)).map_err(device)?;
            let by_h = self.timed(Kind::Copy, || self.card.fetch_range(&by_share, 0, kept.entries)).map_err(device)?;
            let len = walkers.len();
            use rayon::prelude::*;
            let cov: Vec<i128> = kept
                .regions
                .par_iter()
                .map(|wr| {
                    let mut part = vec![0i128; len];
                    for t in 0..wr.places {
                        let s = wr.base + wr.known + t;
                        if stood_h[s] == 0 || site_weight.get(s).is_some_and(|&(m, _)| m == 0) {
                            continue;
                        }
                        let (Some(Some(kp)), Some(offer), Some(operand)) = (wr.scan.kept.get(t), wr.scan.offers.get(t), wr.operands.get(t)) else { continue };
                        let (lo, nn, off) = (kept.lo_host[s] as usize, kept.n_host[s] as usize, kept.off_host[s] as usize);
                        let list = &kept.lists_host[lo..lo + nn];
                        let face = |c: usize| -> u64 { list.iter().position(|&l| l as usize == c).map_or(0, |j| kept.face[off + j]) };
                        let shares: Vec<(usize, i64)> = list.iter().enumerate().filter(|&(j, &c)| (c as usize) < a && by_h[off + j] != 0).map(|(j, &c)| (c as usize, by_h[off + j])).collect();
                        walkers.returned(&wr.marks, &wr.acts, t, operand, &face, kp, offer, classes[s] as usize, dsw_h[s], &shares, &mut part);
                    }
                    part
                })
                .reduce(|| vec![0i128; len], |mut x, y| {
                    for (u, v) in x.iter_mut().zip(y) {
                        *u += v;
                    }
                    x
                });
            let mut held = self.walk_cov.borrow_mut();
            match held.as_mut() {
                Some(sum) => {
                    for (u, v) in sum.iter_mut().zip(cov) {
                        *u += v;
                    }
                }
                None => *held = Some(cov),
            }
        }
        // The covector weighed as each region's state in the joint code (§16.23, the host's `returned_with`).
        if site_weight.iter().any(|&(m, k)| m != k) {
            let (wm, wk): (Vec<u64>, Vec<u64>) = site_weight.iter().copied().unzip();
            let wm_c = self.timed(Kind::Copy, || self.take_up(&wm)).map_err(device)?;
            let wk_c = self.timed(Kind::Copy, || self.take_up(&wk)).map_err(device)?;
            let (mut wmp, mut wkp) = (wm_c.device_ptr(), wk_c.device_ptr());
            self.launch("field_face_weigh", Self::cells((sites * a) as u64), THREADS, &mut [arg(words), arg(&mut wmp), arg(&mut wkp), arg(&mut dzp)])?;
        }
        // [the lead, November 30, the run-time thread's law (`Constitution::heard_second`)] The second face's covector at each compared open
        // place: her logits scaled by her share of the joined mass, the gate's covector a place and each symbol's share's.
        let meet_c = if meet_ab != 0 {
            let cm = alloc64(sites * a)?;
            let (mut dzp2, mut cmp, mut abp) = (dz.device_ptr(), cm.device_ptr(), meet_ab);
            self.launch("field_meet_scale", Self::cells((sites * a) as u64), THREADS, &mut [arg(words), arg(&mut dzp2), arg(&mut cmp), arg(&mut abp)])?;
            Some(cm)
        } else {
            None
        };
        // [the lead, December 2] under the switched series, the kinds' and the switch's covectors at each site from the joined residual
        // (`field_switch_kinds_back`), summed below once her read's covector stands
        let switch_back = match (fovea, heard) {
            (Some((_, _, _, _, _, (pcp, psp, hp), (pwp, wtp, wmp, totp, _, _, kk, _), _)), Some((bins, _, _, _, _))) if switch_rho != 0 => {
                let k = kk as usize;
                let dbk = self.timed(Kind::Alloc, || self.take::<i128>((sites * k).max(1))).map_err(device)?;
                let dsw = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
                let (mut dzq, mut bp, mut wt, mut wm, mut tot, mut pw, mut pc, mut ps, mut h, mut kq, mut rp, mut dbp, mut dsp) = (dz.device_ptr(), bins, wtp, wmp, totp, pwp, pcp, psp, hp, kk, switch_rho, dbk.device_ptr(), dsw.device_ptr());
                // [the formal thread's E1] the runs begun at an edge's weights by class, where the units stand
                let run_ptr = self.fovea_run.borrow().as_ref().map_or(0u64, |b| b.device_ptr());
                let (mut wrp, mut runs) = (if run_ptr == 0 { wtp } else { run_ptr }, u32::from(run_ptr != 0));
                // [the formal thread's V1] and the keys', where they stand
                let key_ptr = self.fovea_key.borrow().as_ref().map_or(0u64, |b| b.device_ptr());
                let (mut wkp, mut keys) = (if key_ptr == 0 { wtp } else { key_ptr }, u32::from(key_ptr != 0));
                // [the formal thread's F1] and the slips', where they stand
                let slip_ptr = self.fovea_slip.borrow().as_ref().map_or(0u64, |b| b.device_ptr());
                let (mut wsp, mut slips) = (if slip_ptr == 0 { wtp } else { slip_ptr }, u32::from(slip_ptr != 0));
                // [the lead, December 3, the formal thread's F2] and the runs begun at a figure's, with the first grade's kind, where they stand
                let (fig_ptr, fig_gb) = self.fovea_fig.borrow().as_ref().map_or((0u64, 0u32), |(b, g)| (b.device_ptr(), *g));
                let (mut wfp, mut figs, mut fgb) = (if fig_ptr == 0 { wtp } else { fig_ptr }, u32::from(fig_ptr != 0), fig_gb);
                self.launch("field_switch_kinds_back", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut dzq), arg(&mut bp), arg(&mut wt), arg(&mut wm), arg(&mut tot), arg(&mut pw), arg(&mut pc), arg(&mut ps), arg(&mut h), arg(&mut kq), arg(&mut rp), arg(&mut dbp), arg(&mut dsp), arg(&mut wrp), arg(&mut runs), arg(&mut wkp), arg(&mut keys), arg(&mut wsp), arg(&mut slips), arg(&mut wfp), arg(&mut figs), arg(&mut fgb)])?;
                if kk == 0 && hp > 0 {
                    return Err(TowerError::Refused("the switched series with a prior and no weighing is not built on the card"));
                }
                // [the lead, December 2, the formal thread's G29] the fovea's own comparison under the switched series, as under the budget
                // (`field_switch_own`, the host's `FoveaRows::hypotheses_own`), at the compared sites
                let ownw = field.fovea.as_ref().map_or(0u32, |f| if f.own { 1 } else if f.own_centres { 2 } else { 0 });
                if ownw != 0 && kk > 0 {
                    let wm: Vec<u64> = site_weight.iter().map(|&(m, _)| m).collect();
                    let wm_c = self.timed(Kind::Copy, || self.take_up(&wm)).map_err(device)?;
                    let Some((_, _, fnp, _, _, _, (_, _, _, _, _, _, _, nonep), _)) = fovea else { return Err(TowerError::Refused("the fovea's own comparison with no fovea")) };
                    let (mut fnq, mut wt2, mut wm2, mut tot2, mut pw2, mut pc2, mut h2, mut k2, mut nn2, mut ow2, mut wmc, mut dbp2) = (fnp, wtp, wmp, totp, pwp, pcp, hp, kk, nonep, ownw, wm_c.device_ptr(), dbk.device_ptr());
                    self.launch("field_switch_own", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut fnq), arg(&mut wt2), arg(&mut wm2), arg(&mut tot2), arg(&mut pw2), arg(&mut pc2), arg(&mut h2), arg(&mut k2), arg(&mut nn2), arg(&mut ow2), arg(&mut wmc), arg(&mut dbp2), arg(&mut wrp), arg(&mut runs), arg(&mut wkp), arg(&mut keys), arg(&mut wsp), arg(&mut slips), arg(&mut wfp), arg(&mut figs), arg(&mut fgb)])?;
                }
                Some((dbk, dsw))
            }
            _ => None,
        };
        let second = match shares {
            Some(_) if meet_ab != 0 || switch_rho != 0 || voting => None,
            Some((bins, _, gt, own_m, own_t)) => {

                // [the lead, November 30] Each place's weight in the joint code: zero leaves it out, and a weight other than one (a region with
                // a declared domain, which the second face does not reach on the line: its strands' open places stand at one) weighs the
                // gate's and the shares' covectors as `field_face_weigh` weighed her logits.
                let (wm, wk): (Vec<u64>, Vec<u64>) = site_weight.iter().copied().unzip();
                let wm_c = self.timed(Kind::Copy, || self.take_up(&wm)).map_err(device)?;
                let wk_c = self.timed(Kind::Copy, || self.take_up(&wk)).map_err(device)?;
                let dgb = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
                let dpi = self.timed(Kind::Alloc, || self.take::<i128>((sites * a).max(1))).map_err(device)?;
                let (mut omp, mut otp, mut bp, mut gp, mut wmp, mut wkp, mut dzp, mut dgp, mut dpp) = (own_m, own_t, bins, gt, wm_c.device_ptr(), wk_c.device_ptr(), dz.device_ptr(), dgb.device_ptr(), dpi.device_ptr());
                self.launch("field_heard_second", Self::warps(sites as u64), THREADS, &mut [arg(words), arg(&mut omp), arg(&mut otp), arg(&mut bp), arg(&mut gp), arg(&mut wmp), arg(&mut wkp), arg(&mut dzp), arg(&mut dgp), arg(&mut dpp)])?;
                Some((dgb, dpi, wm_c))
            }
            None => None,
        };
        // A port's places take their coupling's covector (§16.24), read on the host.
        if !ported.0.is_empty() {
            let at_c = self.timed(Kind::Copy, || self.take_up(&ported.0)).map_err(device)?;
            let rows_c = self.timed(Kind::Copy, || self.take_up(&ported.1)).map_err(device)?;
            let (mut atp, mut rp, mut count) = (at_c.device_ptr(), rows_c.device_ptr(), ported.0.len() as u64);
            self.launch("field_face_set", Self::cells(count * a as u64), THREADS, &mut [arg(words), arg(&mut atp), arg(&mut rp), arg(&mut count), arg(&mut dzp)])?;
        }
        // [the lead, November 30, #1314] The chart's columns' covector from the logits' final covector (`field_chart_back`), fetched for the
        // material past the card's.
        // the chart's read covector a place, held through the ticks' return
        let mut _chart_g = None;
        if let Some((chi, pqm, cc, bb, jj, sp)) = chart {
            let entries = (bb * 2 * jj) as usize;
            let dwb = self.timed(Kind::Alloc, || self.take::<i128>(entries.max(1))).map_err(device)?;
            // the read covector a place, formed once (`field_chart_g`), then one warp an entry; it stands until the ticks' return has read
            // it (the charges' covector at the last tick, `field_chart_dq`)
            let gs = self.timed(Kind::Alloc, || self.take::<i64>((sites * jj as usize).max(1))).map_err(device)?;
            let (mut j0, mut xp, mut dzp0, mut gp0) = (jj, chi, dz.device_ptr(), gs.device_ptr());
            self.launch("field_chart_g", Self::cells((sites * jj as usize) as u64), THREADS, &mut [arg(words), arg(&mut j0), arg(&mut xp), arg(&mut dzp0), arg(&mut gp0)])?;
            let (mut qp, mut c1, mut b1, mut j1, mut gp, mut dwp) = (pqm, cc, bb, jj, gs.device_ptr(), dwb.device_ptr());
            self.launch("field_chart_back", Self::warps(entries as u64), THREADS, &mut [arg(words), arg(&mut qp), arg(&mut c1), arg(&mut b1), arg(&mut j1), arg(&mut gp), arg(&mut dwp)])?;
            let mut cov = self.timed(Kind::Copy, || self.card.fetch_range(&dwb, 0, entries)).map_err(device)?;
            // [the lead, December 1] the symbols' side's covector after the columns', the chart's material order
            let chis = a * jj as usize;
            let dcb = self.timed(Kind::Alloc, || self.take::<i128>(chis.max(1))).map_err(device)?;
            let (mut j2, mut sp2, mut dzp3, mut dcp) = (jj, sp, dz.device_ptr(), dcb.device_ptr());
            self.launch("field_chart_chi_back", Self::warps(chis as u64), THREADS, &mut [arg(words), arg(&mut j2), arg(&mut sp2), arg(&mut dzp3), arg(&mut dcp)])?;
            cov.extend(self.timed(Kind::Copy, || self.card.fetch_range(&dcb, 0, chis)).map_err(device)?);
            // [the lead, December 1] the balance's columns after the symbols' side, where the chart reads one
            if let Some(fc) = *self.facet.borrow() {
                if fc.periods != 0 {
                    let bal = (bb * 2 * jj) as usize;
                    let dbb = self.timed(Kind::Alloc, || self.take::<i128>(bal.max(1))).map_err(device)?;
                    let (mut qp, mut c1, mut b1, mut j1, mut pp, mut gp, mut dbp) = (pqm, cc, bb, jj, fc.periods, gs.device_ptr(), dbb.device_ptr());
                    self.launch("field_chart_bal_back", Self::warps(bal as u64), THREADS, &mut [arg(words), arg(&mut qp), arg(&mut c1), arg(&mut b1), arg(&mut j1), arg(&mut pp), arg(&mut gp), arg(&mut dbp)])?;
                    cov.extend(self.timed(Kind::Copy, || self.card.fetch_range(&dbb, 0, bal)).map_err(device)?);
                }
            }
            let mut held = self.chart_cov.borrow_mut();
            match held.as_mut() {
                Some(sum) => {
                    for (s, v) in sum.iter_mut().zip(cov) {
                        *s += v;
                    }
                }
                None => *held = Some(cov),
            }
            if let Some(fc) = self.facet.borrow_mut().as_mut() {
                fc.g = gs.device_ptr();
            }
            _chart_g = Some(gs);
        }
        // [the lead, December 1] The fovea's map's covector from the logits' final covector (`field_fovea_back`), fetched for the material past
        // the card's.
        if let Some((fcp, fvp, fnp, _, (fc2p, fv2p, fn2p, preview), _, _, _)) = fovea {
            // [the lead, December 1 12:40 UTC] the map over the read's word, `δK` `[D][D]` (the host's `FoveaRows::returned`); [18:20 UTC] and the
            // parafovea's `δK₂` after it where the fovea previews
            let dw = field.declaration.width;
            let dd = dw * dw;
            let entries = if preview != 0 { 2 * dd } else { dd };
            let sites = words.t as usize;
            let dyb = self.timed(Kind::Alloc, || self.take::<i64>((sites * dw).max(1))).map_err(device)?;
            let rb = self.timed(Kind::Alloc, || self.take::<i64>((sites * dw).max(1))).map_err(device)?;
            let r2b = self.timed(Kind::Alloc, || self.take::<i64>(if preview != 0 { (sites * dw).max(1) } else { 1 })).map_err(device)?;
            let dmb = self.timed(Kind::Alloc, || self.take::<i128>(entries.max(1))).map_err(device)?;
            let (mut fc, mut fv, mut fnn, mut dzp4, mut dyp, mut rp) = (fcp, fvp, fnp, dz.device_ptr(), dyb.device_ptr(), rb.device_ptr());
            let (mut fc2, mut fv2, mut fn2, mut r2p, mut pv) = (fc2p, fv2p, fn2p, r2b.device_ptr(), preview);
            self.launch("field_fovea_dyr", (sites as u32).clamp(1, 65_535), THREADS, &mut [arg(words), arg(&mut fc), arg(&mut fv), arg(&mut fnn), arg(&mut dzp4), arg(&mut dyp), arg(&mut rp), arg(&mut fc2), arg(&mut fv2), arg(&mut fn2), arg(&mut r2p), arg(&mut pv)])?;
            let (mut dyp2, mut rp2, mut dmp) = (dyb.device_ptr(), rb.device_ptr(), dmb.device_ptr());
            self.launch("field_fovea_kback", (dw as u32).clamp(1, 65_535), THREADS, &mut [arg(words), arg(&mut dyp2), arg(&mut rp2), arg(&mut dmp)])?;
            if preview != 0 {
                let (mut dyp3, mut r2p3, mut dmp3) = (dyb.device_ptr(), r2b.device_ptr(), dmb.device_ptr() + (dd * std::mem::size_of::<i128>()) as u64);
                self.launch("field_fovea_kback", (dw as u32).clamp(1, 65_535), THREADS, &mut [arg(words), arg(&mut dyp3), arg(&mut r2p3), arg(&mut dmp3)])?;
            }
            let cov = self.timed(Kind::Copy, || self.card.fetch_range(&dmb, 0, entries)).map_err(device)?;
            let mut held = self.fovea_cov.borrow_mut();
            match held.as_mut() {
                Some(sum) => {
                    for (s, v) in sum.iter_mut().zip(cov) {
                        *s += v;
                    }
                }
                None => *held = Some(cov),
            }
        }
        self.outer(words, g, words.read_bias, a, 0, dz.device_ptr(), a, 0, 0, false, true)?;
        // [Brandon, November 15 02:06Z] Through a loud face's sharpness (the host's `Constitution::loud_return`): `δv = rel(β δz, 16)` takes `δz`'s place
        // in the encoding's and the lift's covectors, `κ` and `b` take theirs, and the radial part is the base the chart's adjoint adds to.
        let (sharp_dz, radial) = match loud {
            Some((beta, lambda, plain)) => {
                let dzv = alloc64(sites * a)?;
                let radial = alloc64(sites * dw)?;
                let (mut at, mut dzp, mut vp, mut bp, mut lp, mut sp, mut rp, mut gp, mut dvp, mut radp) = (field.layout().loud as u64, dz.device_ptr(), plain.device_ptr(), beta.device_ptr(), lambda.device_ptr(), fscale.device_ptr(), fread.device_ptr(), g.device_ptr(), dzv.device_ptr(), radial.device_ptr());
                self.launch("field_loud_back", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut at), arg(&mut dzp), arg(&mut vp), arg(&mut bp), arg(&mut lp), arg(&mut sp), arg(&mut rp), arg(&mut gp), arg(&mut dvp), arg(&mut radp)])?;
                (Some(dzv), Some(radial))
            }
            None => (None, None),
        };
        let dz_face = sharp_dz.as_ref().map_or(dz.device_ptr(), |b| b.device_ptr());
        // Through the encoding (§16.26, the host's `returned_with`): `δE(a)_i += Σ_t rel(δz_a y_i, 16)`, `δy = rel(Σ_a δz_a E(a), 16)`,
        // then the lift's own return.
        let dyl = alloc64(sites * dw)?;
        {
            let (mut gp, mut enc, mut dzp, mut yp, mut dyp) = (g.device_ptr(), words.enc, dz_face, lift.device_ptr(), dyl.device_ptr());
            let tiles = (sites as u64).div_ceil(BLANK_TILE);
            self.launch("field_tied_back_e", Self::cells(a as u64 * dw as u64 * tiles), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut enc), arg(&mut dzp), arg(&mut yp)])?;
            let mut enc = words.enc;
            self.launch("field_tied_back_y_tiled", Self::map_grid(dw, sites), THREADS, &mut [arg(words), arg(&mut enc), arg(&mut dzp), arg(&mut dyp)])?;
        }
        // [definition; the lead, November 30] The heard rows' gate covector at each open place (`field_heard_back_dg`), from the lift's.
        let heard_dg = match heard.filter(|_| shares.is_none()) {
            Some((bins, _, _, _, _)) => {
                let dgb = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
                let (mut bp, mut enc, mut dyp, mut dgp) = (bins, words.enc, dyl.device_ptr(), dgb.device_ptr());
                self.launch("field_heard_back_dg", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut enc), arg(&mut dyp), arg(&mut dgp)])?;
                Some(dgb)
            }
            None => None,
        };
        let lift_bias = field.layout().lift_bias as u64;
        self.outer_biased(words, g, words.read, lift_bias, dw, dw, dyl.device_ptr(), dw, fread.device_ptr(), dw, false, true)?;
        self.transposed(words, words.read, dw, dw, dyl.device_ptr(), dw, dr.device_ptr(), false, true)?;
        // [definition; the lead, November 30] The heard rows' return (`crate::field::heard`): through the place (`dv`, and the read's covector
        // before the chart's adjoint), the gate's own covector (fetched for the host's material beyond the card's), the encodings', and the
        // bins' for the heard tick's rows.
        // [the lead, November 30] Under the second face: the gate's covector into the read, its own entries, and the shares' covector,
        // formed above (`field_heard_second`); nothing returns through an encoding.
        // [the lead, December 2] Under the switched series, the kinds' sums and her read's return, and the switch's sums
        if let (Some((dbk, dsw)), Some((_, _, _, _, _, _, (_, _, _, _, _, wup, kk, _), (qbp, sw, _, _)))) = (switch_back.as_ref(), fovea) {
            if kk > 0 {
                self.fovea_kinds_finish(words, dbk, fread, kinds_q(qbp), wup, kk, sw, dr.device_ptr(), sites, dw, field.fovea.as_ref().map_or(0, |f| f.prior.len()), field.fovea.as_ref().filter(|f| f.head_edge).map(|f| 3 + f.prior.len()), field.fovea.as_ref().filter(|f| f.units).map(|f| f.unit_base()))?;
            }
            // [the formal thread's S1] where the switch is read at each place, her read's slopes' sums after the bias's, over the sites inside an act
            let placed = field.fovea.as_ref().is_some_and(|f| f.placed);
            let n_sums = if placed { 2 * dw + 1 } else { dw + 1 };
            let sums = self.timed(Kind::Alloc, || self.take::<i128>(n_sums)).map_err(device)?;
            let inside_u: Vec<u32> = if placed { self.switch_layout.borrow().as_ref().map_or_else(Vec::new, |(inside, _)| inside.iter().map(|&b| u32::from(b)).collect()) } else { Vec::new() };
            if placed && inside_u.len() != sites {
                return Err(TowerError::Refused("a switch read at each place with no record of the sites inside an act"));
            }
            let inside_up = self.timed(Kind::Copy, || self.take_up(if inside_u.is_empty() { &[0u32][..] } else { &inside_u[..] })).map_err(device)?;
            // [the lead, December 2, the formal thread's G55] the switch's slopes read the head's strand face where it is so declared
            let switch_q = if field.fovea.as_ref().is_some_and(|f| f.switch_head && f.asked && f.head) { kinds_q(qbp) } else { qbp };
            let (mut dsp, mut qp, mut one, mut sp) = (dsw.device_ptr(), switch_q, 1u32, sums.device_ptr());
            let (mut frp, mut inp, mut plc) = (fread.device_ptr(), inside_up.device_ptr(), u32::from(placed));
            self.launch("field_switch_sum", 1, THREADS, &mut [arg(words), arg(&mut dsp), arg(&mut qp), arg(&mut one), arg(&mut sp), arg(&mut frp), arg(&mut inp), arg(&mut plc)])?;
            let fetched = self.timed(Kind::Copy, || self.card.fetch_range(&sums, 0, n_sums)).map_err(device)?;
            let mut got = fetched[..dw + 1].to_vec();
            let read_sums = fetched[dw + 1..].to_vec();
            // [the lead, December 2, the formal thread's G22] Where the bias is split or the key carries its gain, each site's switch
            // covector read back: the act's bias takes the sites inside every act and the other bias the rest (the same integers as the
            // kernel's one sum, parted), and each act's row its own sites' sum with its question (`field_switch_row_questions`).
            if let Some((inside, ranges)) = self.switch_layout.borrow().as_ref() {
                let all = self.timed(Kind::Copy, || self.card.fetch_range(dsw, 0, sites)).map_err(device)?;
                if field.fovea.as_ref().is_some_and(|f| f.switch_biases() == 2) {
                    let (mut inner, mut outer) = (0i128, 0i128);
                    for (v, &inn) in all.iter().zip(inside) {
                        if inn { inner += v } else { outer += v }
                    }
                    got[dw] = inner;
                    got.push(outer);
                }
                if field.fovea.as_ref().is_some_and(|f| !f.gain.is_empty()) {
                    let mut kept: Vec<(i128, u32)> = Vec::new();
                    for &(lo, hi) in ranges {
                        let part = &all[lo as usize..hi as usize];
                        if part.iter().any(|&v| v != 0) {
                            kept.push((part.iter().sum(), lo));
                        }
                    }
                    if !kept.is_empty() {
                        let firsts: Vec<u32> = kept.iter().map(|&(_, lo)| lo).collect();
                        let fu = self.timed(Kind::Copy, || self.take_up(&firsts)).map_err(device)?;
                        let qs = self.timed(Kind::Alloc, || self.take::<i32>(kept.len() * dw)).map_err(device)?;
                        let (mut qp2, mut fp, mut rr, mut op) = (switch_q, fu.device_ptr(), kept.len() as u32, qs.device_ptr());
                        self.launch("field_switch_row_questions", Self::cells((kept.len() * dw) as u64), THREADS, &mut [arg(words), arg(&mut qp2), arg(&mut fp), arg(&mut rr), arg(&mut op)])?;
                        let q = self.timed(Kind::Copy, || self.card.fetch_range(&qs, 0, kept.len() * dw)).map_err(device)?;
                        let mut out = self.switch_rows_out.borrow_mut();
                        for (r, &(g, _)) in kept.iter().enumerate() {
                            out.push(holonics_engine::field::fovea::SwitchRow { g, question: q[r * dw..(r + 1) * dw].to_vec() });
                        }
                    }
                }
            }
            // [the formal thread's S1] then her read's slopes' and the gain's (none)
            if placed {
                got.extend(read_sums);
                got.push(0);
            }
            let mut held = self.switch_cov.borrow_mut();
            match held.as_mut() {
                Some(sum) => {
                    for (s, v) in sum.iter_mut().zip(got) {
                        *s += v;
                    }
                }
                None => *held = Some(got),
            }
        }
        // [the lead, December 2] Under the meet, the fovea's kinds take the meet's covector through the fovea's own face
        // (`field_meet_kinds_back`, the host's `FoveaRows::meet_returned`), then the kinds' sums and her read's return as under the budget.
        if let (Some(cm), Some((_, _, _, _, _, (pcp, psp, hp), (pwp, wtp, wmp, totp, _, wup, kk, _), (qbp, sw, abp, _))), Some((bins, _, _, _, _))) = (meet_c.as_ref(), fovea, heard) {
            if kk > 0 {
                let k = kk as usize;
                let dbk = self.timed(Kind::Alloc, || self.take::<i128>((sites * k).max(1))).map_err(device)?;
                let (mut cmp, mut bp, mut wt, mut wm, mut tot, mut pw, mut pc, mut ps, mut h, mut kq, mut ab, mut dbp) = (cm.device_ptr(), bins, wtp, wmp, totp, pwp, pcp, psp, hp, kk, abp, dbk.device_ptr());
                self.launch("field_meet_kinds_back", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut cmp), arg(&mut bp), arg(&mut wt), arg(&mut wm), arg(&mut tot), arg(&mut pw), arg(&mut pc), arg(&mut ps), arg(&mut h), arg(&mut kq), arg(&mut ab), arg(&mut dbp)])?;
                self.fovea_kinds_finish(words, &dbk, fread, kinds_q(qbp), wup, kk, sw, dr.device_ptr(), sites, dw, field.fovea.as_ref().map_or(0, |f| f.prior.len()), field.fovea.as_ref().filter(|f| f.head_edge).map(|f| 3 + f.prior.len()), field.fovea.as_ref().filter(|f| f.units).map(|f| f.unit_base()))?;
            } else if hp > 0 {
                return Err(TowerError::Refused("the meet with a prior and no weighing is not built on the card"));
            }
        }
        let second_dpi = match (heard, second) {
            (Some((bins, gate, _, _, _)), Some((dgb, dpi, wm_c))) => {
                let (mut gp, mut dgp, mut drp) = (gate, dgb.device_ptr(), dr.device_ptr());
                self.launch("field_heard_second_dr", Self::cells((sites * dw) as u64), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut dgp), arg(&mut drp)])?;
                let gc = self.timed(Kind::Alloc, || self.take::<i128>(dw + 1)).map_err(device)?;
                let (mut dgp, mut rp, mut gcp) = (dgb.device_ptr(), fread.device_ptr(), gc.device_ptr());
                self.launch("field_heard_back_gate", Self::cells((dw + 1) as u64), THREADS, &mut [arg(words), arg(&mut dgp), arg(&mut rp), arg(&mut gcp)])?;
                let mut cov = self.timed(Kind::Copy, || self.card.fetch_range(&gc, 0, dw + 1)).map_err(device)?;
                // [the lead, December 1] under the fovea's budget its weight on the fovea's evidence, after the bias
                if let (Some((fcp, fvp, fnp, ftp, _, (pcp, psp, hp), (pwp, wtp, wmp, totp, tkp, wup, kk, nonep_f), (qbp, sw, _, _))), true) = (fovea, field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea)) {
                    let kb = self.timed(Kind::Alloc, || self.take::<i128>(1)).map_err(device)?;
                    let (mut dgp, mut tp, mut kp) = (dgb.device_ptr(), ftp, kb.device_ptr());
                    self.launch("field_fovea_gate_top_back", 1, THREADS, &mut [arg(words), arg(&mut dgp), arg(&mut tp), arg(&mut kp)])?;
                    cov.extend(self.timed(Kind::Copy, || self.card.fetch_range(&kb, 0, 1)).map_err(device)?);
                    // [the lead, December 2] the prior relative to her act takes the shares' covector through each centre's weight
                    // (`field_fovea_prior_back`, the host's `FoveaRows::prior_returned`), fetched for the material past the card's
                    // [the lead, December 2] where her state weighs the hypotheses, every kind's covector at each site
                    // (`field_fovea_kinds_back`, the top's path with it), summed into the slopes and biases and the centres' log-weights
                    // (`field_fovea_kinds_sum`), and returned into her read through the slopes (`field_fovea_kinds_dr`)
                    if kk > 0 {
                        let k = kk as usize;
                        let dbk = self.timed(Kind::Alloc, || self.take::<i128>((sites * k).max(1))).map_err(device)?;
                        let (mut fc, mut fv, mut fnn, mut wt, mut wm, mut tot, mut pw, mut pc, mut ps, mut h, mut kq, mut tk, mut dgp2, mut gp2, mut dp, mut dbp) = (fcp, fvp, fnp, wtp, wmp, totp, pwp, pcp, psp, hp, kk, tkp, dgb.device_ptr(), gate, dpi.device_ptr(), dbk.device_ptr());
                        let ownw = field.fovea.as_ref().map_or(0u32, |f| if f.own { 1 } else if f.own_centres { 2 } else { 0 });
                        let (mut nonep, mut ownq, mut wmc) = (nonep_f, ownw, wm_c.device_ptr());
                        self.launch("field_fovea_kinds_back", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut fc), arg(&mut fv), arg(&mut fnn), arg(&mut wt), arg(&mut wm), arg(&mut tot), arg(&mut pw), arg(&mut pc), arg(&mut ps), arg(&mut h), arg(&mut kq), arg(&mut tk), arg(&mut dgp2), arg(&mut gp2), arg(&mut dp), arg(&mut dbp), arg(&mut nonep), arg(&mut ownq), arg(&mut wmc)])?;
                        self.fovea_kinds_finish(words, &dbk, fread, kinds_q(qbp), wup, kk, sw, dr.device_ptr(), sites, dw, field.fovea.as_ref().map_or(0, |f| f.prior.len()), field.fovea.as_ref().filter(|f| f.head_edge).map(|f| 3 + f.prior.len()), field.fovea.as_ref().filter(|f| f.units).map(|f| f.unit_base()))?;
                    } else if hp > 0 {
                        let pb = self.timed(Kind::Alloc, || self.take::<i128>(hp as usize)).map_err(device)?;
                        let (mut fc, mut fv, mut fnn, mut pc, mut ps, mut h, mut dp, mut pbp) = (fcp, fvp, fnp, pcp, psp, hp, dpi.device_ptr(), pb.device_ptr());
                        self.launch("field_fovea_prior_back", hp, THREADS, &mut [arg(words), arg(&mut fc), arg(&mut fv), arg(&mut fnn), arg(&mut pc), arg(&mut ps), arg(&mut h), arg(&mut dp), arg(&mut pbp)])?;
                        let back = self.timed(Kind::Copy, || self.card.fetch_range(&pb, 0, hp as usize)).map_err(device)?;
                        let mut held = self.prior_cov.borrow_mut();
                        match held.as_mut() {
                            Some(sum) => {
                                for (s, v) in sum.iter_mut().zip(back) {
                                    *s += v;
                                }
                            }
                            None => *held = Some(back),
                        }
                    }
                }
                // [the lead, November 30] The woven return (`field_heard_woven_back`): the joint's covector back through the strings'
                // product into each string's row (for its own tick's reverse) and each grip (after the gate's entries).
                let dpi = match woven {
                    Some((rows, grips, strings)) => {
                        let k = strings.len();
                        let wdp = self.timed(Kind::Alloc, || self.take::<i128>((k * sites * a).max(1))).map_err(device)?;
                        let wg = self.timed(Kind::Alloc, || self.take::<i128>((sites * k).max(1))).map_err(device)?;
                        let (mut rp, mut kk, mut gp, mut bp, mut dp, mut wmp, mut wdpp, mut wgp) = (rows, k as u32, grips, bins, dpi.device_ptr(), wm_c.device_ptr(), wdp.device_ptr(), wg.device_ptr());
                        self.launch("field_heard_woven_back", Self::warps(sites as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut kk), arg(&mut gp), arg(&mut bp), arg(&mut dp), arg(&mut wmp), arg(&mut wdpp), arg(&mut wgp)])?;
                        let gk = self.timed(Kind::Alloc, || self.take::<i128>(k.max(1))).map_err(device)?;
                        let (mut kk, mut wgp, mut gkp) = (k as u32, wg.device_ptr(), gk.device_ptr());
                        self.launch("field_heard_woven_grips", Self::cells(k as u64), THREADS, &mut [arg(words), arg(&mut kk), arg(&mut wgp), arg(&mut gkp)])?;
                        cov.extend(self.timed(Kind::Copy, || self.card.fetch_range(&gk, 0, k)).map_err(device)?);
                        wdp
                    }
                    None => dpi,
                };
                let mut held = self.heard_cov.borrow_mut();
                match held.as_mut() {
                    Some(sum) => {
                        for (s, v) in sum.iter_mut().zip(cov) {
                            *s += v;
                        }
                    }
                    None => *held = Some(cov),
                }
                // [the lead, December 1] under the fovea's budget the shares' covector returns nowhere (its placement is held)
                if field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea) {
                    None
                } else {
                    Some(dpi)
                }
            }
            _ => None,
        };
        let heard_dpi = match (heard, heard_dg.as_ref()) {
            (Some((bins, gate, gt, _, _)), Some(dgb)) => {
                let dv = alloc64(sites * dw)?;
                let (mut gp, mut tp, mut dgp, mut dyp, mut dvp, mut drp) = (gate, gt, dgb.device_ptr(), dyl.device_ptr(), dv.device_ptr(), dr.device_ptr());
                self.launch("field_heard_back_dv", Self::cells((sites * dw) as u64), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut tp), arg(&mut dgp), arg(&mut dyp), arg(&mut dvp), arg(&mut drp)])?;
                let gc = self.timed(Kind::Alloc, || self.take::<i128>(dw + 1)).map_err(device)?;
                let (mut dgp, mut rp, mut gcp) = (dgb.device_ptr(), fread.device_ptr(), gc.device_ptr());
                self.launch("field_heard_back_gate", Self::cells((dw + 1) as u64), THREADS, &mut [arg(words), arg(&mut dgp), arg(&mut rp), arg(&mut gcp)])?;
                let cov = self.timed(Kind::Copy, || self.card.fetch_range(&gc, 0, dw + 1)).map_err(device)?;
                // every reverse of the run adds its own (a run that returns more than once sums them, as the card's covector does)
                let mut held = self.heard_cov.borrow_mut();
                match held.as_mut() {
                    Some(sum) => {
                        for (s, v) in sum.iter_mut().zip(cov) {
                            *s += v;
                        }
                    }
                    None => *held = Some(cov),
                }
                let (mut gp, mut enc, mut bp, mut dvp) = (g.device_ptr(), words.enc, bins, dv.device_ptr());
                self.launch("field_heard_back_e", Self::cells((a * dw) as u64), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut enc), arg(&mut bp), arg(&mut dvp)])?;
                let dpi = self.timed(Kind::Alloc, || self.take::<i128>((sites * a).max(1))).map_err(device)?;
                let (mut enc, mut dvp, mut dp) = (words.enc, dv.device_ptr(), dpi.device_ptr());
                self.launch("field_heard_back_dpi", Self::cells((sites * a) as u64), THREADS, &mut [arg(words), arg(&mut enc), arg(&mut dvp), arg(&mut dp)])?;
                Some(dpi)
            }
            _ => second_dpi,
        };
        self.ratio_adjoint(words, fread.device_ptr(), fscale.device_ptr(), dr.device_ptr(), radial.as_ref().map_or(0, |b| b.device_ptr()), dx.device_ptr(), true)?;
        // A tower's packets' reverse buffers, beside the fine field's.
        let cback = match (tower.as_mut(), field.scale.as_deref()) {
            (Some((tr, tb)), Some(s)) => Some(self.back_buffers(&s.coarse, &mut tr.cwords, tb.st.sites, tb.st.pairs, None)?),
            _ => None,
        };
        // [§16.44] One set of the clocks' and moments' covectors a clock: the pass's (the first tick and the opening), and
        // each tick's own where its blanks ran at the faces the tick before gave them.
        let own: Vec<Option<[Pooled<'c, i128>; 3]>> = clocks
            .iter()
            .map(|c| {
                c.as_ref()
                    .map(|_| -> Result<[Pooled<'c, i128>; 3]> {
                        let zeroed = |len: usize| self.timed(Kind::Alloc, || self.take_zeroed::<i128>(len.max(1))).map_err(device);
                        Ok([zeroed(sites * m2)?, zeroed(paced * sites)?, zeroed(paced * sites)?])
                    })
                    .transpose()
            })
            .collect::<Result<_>>()?;
        let covectors = |at: usize| -> [u64; 3] { own.get(at).and_then(Option::as_ref).map_or([dm.device_ptr(), gtau.device_ptr(), gsig.device_ptr()], |b| [b[0].device_ptr(), b[1].device_ptr(), b[2].device_ptr()]) };
        for (at, tick) in ticks.iter().enumerate().rev() {
            self.tick.set(Some(RETURN_TICK + at as u32));
            set_clock(words, clocks.get(at).and_then(Option::as_ref), base_clock);
            let [dmp, gtp, gsp] = covectors(at);
            (words.gtau, words.gsig) = (gtp, gsp);
            // [the lead, November 30] The heard rows' covector for this tick: the block's own head's (one string), or each woven string's
            // own row at its head where the tick is that string's.
            let heard_rows: Vec<(usize, u64)> = match (heard_dpi.as_ref(), woven, field.heard.as_ref()) {
                (Some(b), Some((_, _, strings)), _) => strings.iter().enumerate().filter(|&(_, &(tk, _))| tk == at).map(|(j, &(_, hk))| (hk, b.device_ptr() + (j * sites * a * std::mem::size_of::<i128>()) as u64)).collect(),
                (Some(b), None, Some(hr)) if hr.tick == at => vec![(hr.head, b.device_ptr())],
                _ => Vec::new(),
            };
            self.tick_back(field, words, tick, at, g, &back, dmp, sites, true, &heard_rows)?;
            if let (Some((tr, tb)), Some(cb)) = (tower.as_mut(), cback.as_ref()) {
                if at == tr.split {
                    self.tower_back(field, words, tr, tb, &back, cb)?;
                }
            }
            // [§16.44] A tick's own clock was read off the state this tick began from: its moments and rates return now,
            // and each blank's clock returns through its face into that state's covector (the host's `clock_return`).
            if let Some(clock) = clocks.get(at).and_then(Option::as_ref) {
                self.moments_return_at(field, words, g, dmp, regions, sites)?;
                if paced > 0 {
                    // [realization; theory, November 13, P58 item 2] Unzeroed: `field_pace_kappa_back` writes every `(paced head, site)` word, each
                    // region's sites from its last to its first, before `field_pace_c_back` and `field_blank_dz` read them.
                    let dkappa = self.timed(Kind::Alloc, || self.take::<i128>((paced * sites).max(1))).map_err(device)?;
                    // [the lead, November 25] The fade rows' share of the skin clock's covector, where the classes fade at their own rates.
                    let dfade = if field.declaration.fade_rate { Some(self.timed(Kind::Alloc, || self.take::<i128>((paced * sites).max(1))).map_err(device)?) } else { None };
                    let (mut dkp, mut gp) = (dkappa.device_ptr(), g.device_ptr());
                    let mut dfp = dfade.as_ref().map_or(0u64, |b| b.device_ptr());
                    self.launch("field_pace_kappa_back", ((paced * regions) as u64).clamp(1, 65_535) as u32, PACE_SCAN_THREADS, &mut [arg(words), arg(&mut dkp), arg(&mut dfp)])?;
                    self.launch("field_pace_c_back", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words), arg(&mut dkp), arg(&mut gp)])?;
                    if dfade.is_some() {
                        self.launch("field_pace_fade_back", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words), arg(&mut dfp), arg(&mut gp)])?;
                    }
                    self.blank_back(field, words, clock, &dkappa, g, dx, sites)?;
                }
            }
        }
        self.tick.set(None);
        set_clock(words, None, base_clock);
        (words.gtau, words.gsig) = (gtau.device_ptr(), gsig.device_ptr());
        // [the Opus thread's order of December 4 (the write-back, arm A)] Where the ring wrote into the medium, the medium's covector at the
        // ticks' start is fetched here for the ring's return (`RingRows::returned_written`, taken once the reverse ends).
        if self.ring_written.borrow().is_some() {
            *self.ring_dx.borrow_mut() = Some(self.timed(Kind::Copy, || self.card.fetch_range(dx, 0, sites * dw)).map_err(device)?);
        }
        // [arm B′] a second reverse read for the medium's covector alone ends here
        if self.dx_only.get() {
            return Ok(());
        }
        // The moment's chart into the face (§16.22, the host's `returned_with`): `δC += Σ_t δx⁰_t s_tᵀ`, `δb += Σ_t δx⁰_t`,
        // and the moments' covector `δs_t += Cᵀ δx⁰_t` (formed in `dq`, free past the ticks) joined to the values' and probes'.
        let (mface, mface_bias, _) = moment_face(field);
        self.outer_biased(words, g, mface, mface_bias, dw, m2, dx.device_ptr(), dw, words.moment, m2, true, false)?;
        self.transposed(words, mface, dw, m2, dx.device_ptr(), dw, dq.device_ptr(), false, false)?;
        let (mut cp, mut dmp) = (dq.device_ptr(), dm.device_ptr());
        self.launch("field_moment_accumulate", Self::cells((sites * m2) as u64), THREADS, &mut [arg(words), arg(&mut cp), arg(&mut dmp)])?;
        // [the lead, November 25] The second fades' chart into the face (the host's `returned_with`): `δC′ += Σ_t δx⁰_t s′_tᵀ`, and the second
        // moments' covector `δs′_t = C′ᵀ δx⁰_t` in a buffer of its own, returned below at the second skins.
        let second_dm = match self.second_fade.get() {
            Some(s2) => {
                let (tface, _) = twin_face(field);
                self.outer_biased(words, g, tface, u64::MAX, dw, m2, dx.device_ptr(), dw, s2.moment, m2, true, false)?;
                let dq2 = self.timed(Kind::Alloc, || self.take::<i64>((sites * m2).max(1))).map_err(device)?;
                self.transposed(words, tface, dw, m2, dx.device_ptr(), dw, dq2.device_ptr(), false, false)?;
                let dm2 = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((sites * m2).max(1))).map_err(device)?;
                let (mut cp, mut dmp) = (dq2.device_ptr(), dm2.device_ptr());
                self.launch("field_moment_accumulate", Self::cells((sites * m2) as u64), THREADS, &mut [arg(words), arg(&mut cp), arg(&mut dmp)])?;
                Some(dm2)
            }
            None => None,
        };
        // [definition; the lead, November 18, the frontier record §6] **The open places' moments return** (the host's `strand_returned`): an
        // open place read the known stream's retarded cavity moment of its place at every tick and in its opening, so its moments' covector,
        // summed over them, is that cavity moment's: taken to the place's known site in a buffer of its own (`field_twin_take_wide`, which
        // leaves the known stream's own covector in `dm`), returned once through the cavity's return on the forward the batch kept
        // (`Resident::strand_cavity`), into `g` and the base clock's covectors.
        let strand_cavity = self.strand_cavity.borrow_mut().take();
        let twin_dm = if words.region_heard != 0 {
            let taken = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((sites * m2).max(1))).map_err(device)?;
            let (mut sp, mut tp, mut stride) = (dm.device_ptr(), taken.device_ptr(), m2 as u32);
            self.launch("field_twin_take_wide", Self::cells((sites * m2) as u64), THREADS, &mut [arg(words), arg(&mut sp), arg(&mut tp), arg(&mut stride)])?;
            Some(taken)
        } else {
            None
        };
        // The open places' second moments' covector, taken to their known sites as the first's.
        let second_taken = match (second_dm.as_ref(), words.region_heard != 0) {
            (Some(dm2), true) => {
                let taken = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((sites * m2).max(1))).map_err(device)?;
                let (mut sp, mut tp, mut stride) = (dm2.device_ptr(), taken.device_ptr(), m2 as u32);
                self.launch("field_twin_take_wide", Self::cells((sites * m2) as u64), THREADS, &mut [arg(words), arg(&mut sp), arg(&mut tp), arg(&mut stride)])?;
                Some(taken)
            }
            _ => None,
        };
        // The moments' return (§15.1): each moment mode's value covector, summed over the ticks that read one clock,
        // through the strands to the families on that clock (the host's `moments_return`); then the clocks return to
        // their paces (§16, §16.16): `δκ` by suffix sums, then `δc[u] += Σ_(u_t = u) δκ_t` on the class sheet, a blank's by
        // the shares of the face its clock read (§16.44); the opening takes nothing.
        {
            let [dmp, gtp, gsp] = [dm.device_ptr(), gtau.device_ptr(), gsig.device_ptr()];
            set_clock(words, None, base_clock);
            (words.gtau, words.gsig) = (gtp, gsp);
            self.moments_return_at(field, words, g, dmp, regions, sites)?;
            // [the lead, November 25] The second fades' moments return on the base clock at the second skins (its skins formed again for
            // them), into `g`, the base clock's covectors and the second fades; a strand's open places' through the second cavity.
            if let (Some(w2), Some(dm2)) = (self.second_words(words), second_dm.as_ref()) {
                self.clock_fill(field, &w2, sites)?;
                self.moments_return_at(field, &w2, g, dm2.device_ptr(), regions, sites)?;
                if let (Some(taken2), Some(sc)) = (second_taken.as_ref(), strand_cavity.as_ref().and_then(|c| c.second.as_deref())) {
                    if let Some(k2) = sc.keep.as_ref() {
                        self.cavity_back(field, &w2, k2, &sc.sb, &sc.sa, taken2, g, sites)?;
                    }
                }
            }
            if let Some(taken) = twin_dm.as_ref() {
                let cavity = strand_cavity.as_ref().ok_or(TowerError::Refused("a strand batch's reverse without its cavity's forward"))?;
                if let Some(k) = cavity.keep.as_ref() {
                    self.cavity_back(field, words, k, &cavity.sb, &cavity.sa, taken, g, sites)?;
                }
                // An open place's clock is the clock of the known site before it and one bare stride: its covector is that site's.
                if paced > 0 {
                    let (mut tp, mut sp) = (gtp, gsp);
                    self.launch("field_twin_clock_back", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words), arg(&mut tp), arg(&mut sp)])?;
                }
            }
            if paced > 0 {
                // [P58 item 2] Unzeroed, as each tick's: `field_pace_kappa_back` writes every word before `field_pace_c_back` reads it.
                let dkappa = self.timed(Kind::Alloc, || self.take::<i128>((paced * sites).max(1))).map_err(device)?;
                let dfade = if field.declaration.fade_rate { Some(self.timed(Kind::Alloc, || self.take::<i128>((paced * sites).max(1))).map_err(device)?) } else { None };
                let (mut dkp, mut gp) = (dkappa.device_ptr(), g.device_ptr());
                let mut dfp = dfade.as_ref().map_or(0u64, |b| b.device_ptr());
                self.launch("field_pace_kappa_back", ((paced * regions) as u64).clamp(1, 65_535) as u32, PACE_SCAN_THREADS, &mut [arg(words), arg(&mut dkp), arg(&mut dfp)])?;
                self.launch("field_pace_c_back", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words), arg(&mut dkp), arg(&mut gp)])?;
                if dfade.is_some() {
                    self.launch("field_pace_fade_back", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words), arg(&mut dfp), arg(&mut gp)])?;
                }
            }
        }
        set_clock(words, None, base_clock);
        (words.gtau, words.gsig) = (gtau.device_ptr(), gsig.device_ptr());
        // The opening: each site's row of the encoding and its strand neighbours' rows of theirs (a
        // carried site's mixture by its shares), the entries partitioned by row once for each encoding
        // (a neighbour only within the site's region: the next site is the region's own when its place
        // is not the first). A plain row is a share of `2^16`.
        let terms = |s: usize, t: u32| -> Vec<(usize, u32, u32)> {
            let (from, to) = (mix_off[s] as usize, mix_off[s + 1] as usize);
            if from == to {
                return vec![(if unresolved[s] != 0 { a } else { classes[s] as usize }, t, 1 << STATE_BITS)];
            }
            (from..to).map(|k| (mix_class[k] as usize, t, mix_share[k])).collect()
        };
        let own: Vec<(usize, u32, u32)> = (0..sites).flat_map(|t| terms(t, t as u32)).collect();
        // [the strand's two streams] The site whose row an opening's `E₋` read: the site before it, and for an open place of a strand's second
        // stream the known site before its place (`field_open`); none at a region's first site or the first place.
        let heard = self.strand_heard.borrow().clone();
        let mut region_of = Vec::with_capacity(sites);
        let mut at_region = usize::MAX;
        for &p in site_pos.iter().take(sites) {
            if p == 0 {
                at_region = at_region.wrapping_add(1);
            }
            region_of.push(at_region);
        }
        let prev = |t: usize| -> Option<usize> {
            match heard.get(region_of[t]) {
                Some(&n) if site_pos[t] >= n => (site_pos[t] > n).then(|| t - n as usize - 1),
                _ => (site_pos[t] > 0).then(|| t - 1),
            }
        };
        let before: Vec<(usize, u32, u32)> = (0..sites).filter_map(|t| prev(t).map(|s| (s, t))).flat_map(|(s, t)| terms(s, t as u32)).collect();
        // [the known stream] No after row was read (`FieldWords::before`), and none takes a covector.
        // [the record of the two streams §15] With the word (the second bit of `FieldWords::before`) the row of the site after was read at the
        // second site before: a known site's the site two before it, an open place's the known site two before its place.
        let second = |t: usize| -> Option<usize> {
            match heard.get(region_of[t]) {
                Some(&n) if site_pos[t] >= n => (site_pos[t] >= n + 2).then(|| t - n as usize - 2),
                _ => (site_pos[t] >= 2).then(|| t - 2),
            }
        };
        let after: Vec<(usize, u32, u32)> = if words.before >= 3 {
            (0..sites).filter_map(|t| second(t).map(|s| (s, t))).flat_map(|(s, t)| terms(s, t as u32)).collect()
        } else {
            (0..sites).filter(|&t| words.before == 0 && t + 1 < sites && site_pos[t + 1] > 0).flat_map(|t| terms(t + 1, t as u32)).collect()
        };
        for (base, rows) in [(words.enc, own), (words.enc_before, before), (words.enc_after, after)] {
            let (rows_sites, rows_shares, segments) = encoding_partition(&rows, a + 1);
            let count = (segments.len() / 3) as u32;
            if count == 0 {
                continue;
            }
            let rows_sites_c = self.timed(Kind::Copy, || self.take_up(&rows_sites)).map_err(device)?;
            let rows_shares_c = self.timed(Kind::Copy, || self.take_up(&rows_shares)).map_err(device)?;
            let segments_c = self.timed(Kind::Copy, || self.take_up(&segments)).map_err(device)?;
            let (mut gp, mut dxp, mut rsp, mut rwp, mut sgp, mut count, mut base) = (g.device_ptr(), dx.device_ptr(), rows_sites_c.device_ptr(), rows_shares_c.device_ptr(), segments_c.device_ptr(), count, base);
            self.launch("field_encoding", Self::cells(count as u64 * dw as u64), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut dxp), arg(&mut rsp), arg(&mut rwp), arg(&mut sgp), arg(&mut count), arg(&mut base)])?;
        }
        // [definition; agent-inferred, November 14, the ring record §4] **The mark's return** (the host's `Constitution::opening_return` at a marked site):
        // on a field's second read each silent site's rows above gave its open row `dx`; its mark adds `−release(α_b dx, 24)` there, each class's
        // `release(w_c release(α_b dx, 24), 16)` and the strength's `Σ_i dx_i Δ_i`, in every encoding its row enters (`field_mark_back`, then
        // `field_mark_rows` over the kept `release(α_b dx, 24)`).
        if words.mark_share != 0 {
            let marked: Vec<u32> = (0..sites).filter(|&s| unresolved[s] != 0 && mix_off[s] == mix_off[s + 1]).map(|s| s as u32).collect();
            if !marked.is_empty() {
                let count = marked.len();
                let marked_c = self.timed(Kind::Copy, || self.take_up(&marked)).map_err(device)?;
                // Unzeroed: `field_mark_back` writes every word `[b][k][i]` before `field_mark_rows` reads it.
                let adx = alloc64(3 * count * dw)?;
                let (mut gp, mut dxp, mut mp, mut cnt, mut ap) = (g.device_ptr(), dx.device_ptr(), marked_c.device_ptr(), count as u32, adx.device_ptr());
                self.launch("field_mark_back", Self::cells((count * dw) as u64), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut dxp), arg(&mut mp), arg(&mut cnt), arg(&mut ap)])?;
                self.launch("field_mark_rows", Self::cells((3 * (a + 1) * dw * count.div_ceil(64)) as u64), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut mp), arg(&mut cnt), arg(&mut ap)])?;
            }
        }
        Ok(())
    }
}
