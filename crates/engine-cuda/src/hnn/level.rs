//! **A level on its news, on the card.** The launches of the host's level (`crates/engine/src/level.rs` and `field/scale.rs`, whose
//! first lines state the equations, the kind and the Lean and atlas owners); the host cuts the epochs from the news the card reads.
//! THE_ENGINE §3 lists each kernel beside the phase it serves, and the host is the reference these bits are read against
//! (`athena parity`).

#[allow(unused_imports)]
use crate::hnn::field::*;
#[allow(unused_imports)]
use core::ffi::c_void;
#[allow(unused_imports)]
use std::time::Instant;
#[allow(unused_imports)]
use holonics_engine::field::{band_bits, landmarks_of, BlankClocks, CarryGates, Constitution, Declaration, ReadLogits, Realization, HeldRows, NearOffsets, RealizationCounters, RowCurrent, Region, Scale, TickRead, NEAR, SHARE_BITS, STATE_BITS};
#[allow(unused_imports)]
use holonics_engine::field::{bank_rotations, level_cut_units, level_section, strand_face_reads, strand_face_terms, strand_level_cut_units, PACE_BITS};
#[allow(unused_imports)]
use holonics_engine::field::{TowerError, TowerFace, MATERIAL_BITS};
#[allow(unused_imports)]
use crate::cuda::{Dim3, Module};
#[allow(unused_imports)]
use crate::hnn::card::{Card, CardBuffer, CardError};

/// A level above for a run ([`Resident::tower_run`]): the level's field's words and buffers, the glue's material (read by the
/// level's words pointed at it), each level's covector, and the cut's section and half turn.
pub(crate) struct TowerRun<'c> {
    pub(crate) cwords: Words,
    pub(crate) glue_at: u64,
    pub(crate) _cup: Upload<'c>,
    pub(crate) _glue: Pooled<'c, i32>,
    pub(crate) cg: Option<Pooled<'c, i128>>,
    pub(crate) gg: Option<Pooled<'c, i128>>,
    pub(crate) harmonics: usize,
    pub(crate) split: usize,
    pub(crate) section: i64,
    pub(crate) pi: i128,
    pub(crate) offsets: (usize, usize, usize, usize, usize),
    pub(crate) reach_a: u64,
    pub(crate) reach_b: u64,
    /// [the record of the two streams §11] Where the run is of passages read by two streams on a tower that carries its one-sided block
    /// (the host's `Constitution::scale_forward_before`): the block's offsets `B⁻`, `b_B⁻` in the glue and `B⁻`'s reach. The level's
    /// words then carry the known stream's word (`FieldWords::before`), so its ticks hear only the epochs before.
    pub(crate) before: Option<(usize, usize, u64)>,
    /// [the lead, November 28, the review's step 2] The level's face (`Scale::face`), placed on the host beside the card: its covector
    /// over the glue (added into the glue's after its fetch) and its reading, summed over the run's batches (a host realization of the
    /// engine's own `face_read` on the level's read the card formed; every bit the host's).
    pub(crate) face_g: Option<Vec<i128>>,
    pub(crate) face_code: (i64, usize, usize),
    /// [the review's step 3] The level's read after its ticks, fetched for the face, kept for the join (`Scale::join`) once her faces stand.
    pub(crate) face_read: Vec<i32>,
    /// [step (a), `Scale::face_through`] The face's covector on the level's read (`[j][D₁]` on `2^(−24)` over the batch's epochs), formed on
    /// the host beside the face and run through the level's ticks and restriction on the card.
    pub(crate) face_dr: Vec<i64>,
    /// [`Scale::face_bank`] The slow store's read's covector from the face (`[j][2 R D₁]` on `2^(−24)`), formed on the host and run through
    /// the bank's reverse on the card.
    pub(crate) face_dbank: Vec<i64>,
    /// [`Scale::face_count`] each strand region's counted units' logit terms by its epochs (in `TowerBatch::unit_face`'s order), what the
    /// join reads its faces with.
    pub(crate) face_extras: Vec<Vec<Vec<(usize, i64)>>>,
    /// [a realization, November 29] The held units the face is normalized over ([`holonics_engine::field::unit_face::FaceUnits`]), listed
    /// once a run: the unit store stands through a run (a deposit founds units between runs), and listing it peels every cell of the
    /// store, which each batch's read and each join did again.
    pub(crate) face_units: Option<holonics_engine::field::unit_face::FaceUnits>,
}

/// A site that reads no epoch (`LEVEL_NONE` in `kernels/field.cu`).
pub(crate) const LEVEL_NONE: u32 = u32::MAX;

/// A strand batch's tables for the level ([`Resident::tower_batch`]): each fine site's own epoch (an open place none), each epoch's run
/// of known sites (`lo`, `hi`), and the two runs of sites that read it (the known sites of the epoch after it, `lo1`, `hi1`, and the open
/// places that stand in that epoch, `lo2`, `hi2`). [`TowerBatch::epoch`] then holds the epoch each site reads.
pub(crate) struct StrandTables<'c> {
    pub(crate) own: Pooled<'c, u32>,
    pub(crate) lo: Pooled<'c, u32>,
    pub(crate) hi: Pooled<'c, u32>,
    pub(crate) lo1: Pooled<'c, u32>,
    pub(crate) hi1: Pooled<'c, u32>,
    pub(crate) lo2: Pooled<'c, u32>,
    pub(crate) hi2: Pooled<'c, u32>,
}

/// A level's epochs for one batch ([`Resident::tower_batch`]): the epochs staged as the level's regions, each fine place's epoch, its
/// harmonics, the epochs' fine offsets, and the per-pass buffers.
pub(crate) struct TowerBatch<'c> {
    pub(crate) st: Staged<'c>,
    pub(crate) ticks: Vec<Tick<'c>>,
    pub(crate) _trips: Pooled<'c, i128>,
    pub(crate) _moment: Pooled<'c, i64>,
    pub(crate) pr: Pooled<'c, i64>,
    pub(crate) _clocks: Vec<Pooled<'c, i64>>,
    pub(crate) _plain: Pooled<'c, u8>,
    pub(crate) split_read: Pooled<'c, i32>,
    pub(crate) split_scale: Pooled<'c, i128>,
    pub(crate) restricted: Pooled<'c, i64>,
    pub(crate) read1: Pooled<'c, i32>,
    pub(crate) scale1: Pooled<'c, i128>,
    pub(crate) pad: Pooled<'c, i64>,
    pub(crate) epoch: Pooled<'c, u32>,
    pub(crate) harmonics: Pooled<'c, i64>,
    pub(crate) off: Pooled<'c, u32>,
    /// The level's skin addresses, its clock's skins and near phases (the stores the fine batch keeps for its own clock).
    pub(crate) _saddr: Pooled<'c, i64>,
    pub(crate) _stores: Vec<Pooled<'c, u32>>,
    /// A strand batch's tables ([`StrandTables`]).
    pub(crate) strand: Option<StrandTables<'c>>,
    /// [the lead, November 23] The level's receipt (`Scale::receipt`, the host's `scale_forward_before`): the open places that read an
    /// epoch (a mask over the fine sites) and each one's covector of its prolonged row through the opening's reader, written by the forward
    /// and joined on the level's route alone in the reverse.
    pub(crate) receipt: Option<(Pooled<'c, u8>, Pooled<'c, i64>)>,
    /// [the lead, November 27] The level's strand face (`Scale::strand`, the host's `scale_forward_before`): each known site's terms on
    /// the fine rings from its epoch's site (`[t][H]` on `2^(−30)`, zero at the open places) and its symbol's word read as a ratio to its
    /// own power (`[t][D₀]`), both from the engine's own `strand_face_terms` and `strand_face_reads`, which the restriction charts in
    /// place of the news harmonics and the reads at the split.
    pub(crate) face: Option<(Pooled<'c, i64>, Pooled<'c, i32>)>,
    /// [the lead, November 27] The level's slow store (`Scale::bank`, the host's `bank_forward`): each epoch's turn on every ring
    /// (`[j][R][2]` on `2^(−30)`, from the engine's own `bank_rotations`, each region's first epoch zero), and the bank's read with its
    /// lanes' scales, written by the forward and read by the reverse.
    pub(crate) bank: Option<BankBuffers<'c>>,
    /// [the lead, November 28] The level's face (`Scale::face`): each strand region's first epoch in the batch, its known stream's anchors
    /// and its known classes, for the host's face beside the card, and the region's first site in the batch.
    pub(crate) unit_face: Vec<(usize, Vec<usize>, Vec<usize>, usize)>,
}

/// The level's slow store's buffers on the card ([`TowerBatch::bank`]).
pub(crate) struct BankBuffers<'c> {
    pub(crate) rot: Pooled<'c, i64>,
    pub(crate) read: Pooled<'c, i32>,
    pub(crate) scale: Pooled<'c, i128>,
}

impl<'c> Resident<'c> {

    /// [definition; agent-inferred, November 3] **A tower's packets' level on the card** (the host's `field::scale`): the
    /// packets' field uploaded beside the fine one (reading its resident exponential), the glue uploaded, and each level's
    /// covector where the run returns one.
    /// `one_sided`: the known stream's word of a run of passages read by two streams (`FieldWords::before`, one or two), zero otherwise.
    pub(crate) fn tower_run(&self, field: &Constitution, s: &Scale, face: u64, returning: bool, one_sided: u64) -> Result<TowerRun<'c>> {
        // The coarse field's upload leaves the fine field's second fades as they stand ([`SecondFade`]).
        let fine_second = self.second_fade.get();
        let (mut cwords, cup, _) = self.upload(&s.coarse, Some(face))?;
        self.second_fade.set(fine_second);
        let glue = self.timed(Kind::Copy, || self.take_up(&s.glue)).map_err(device)?;
        let offsets = s.glue_offsets(field.declaration.width);
        let (a, ab, b, bb, _) = offsets;
        let reach = |from: usize, to: usize| s.glue[from..to].iter().map(|v| v.unsigned_abs() as u64).max().unwrap_or(0);
        let cg = if returning { Some(self.timed(Kind::Alloc, || self.take_zeroed::<i128>(s.coarse.theta.len())).map_err(device)?) } else { None };
        // (the glue's whole covector: where the level carries its one-sided block, a run of the law leaves that block's at zero)
        let gg = if returning { Some(self.timed(Kind::Alloc, || self.take_zeroed::<i128>(s.glue.len())).map_err(device)?) } else { None };
        cwords.gcov = cg.as_ref().map_or(0, |g| g.device_ptr());
        let _ = (ab, bb);
        let before = if one_sided != 0 {
            let (b2, bb2, _) = s.before_offsets(field.declaration.width).ok_or(TowerError::Refused("a strand's level on a tower without its one-sided block"))?;
            cwords.before = one_sided;
            Some((b2, bb2, reach(b2, bb2)))
        } else {
            None
        };
        let face_g = (returning && s.face.is_some()).then(|| vec![0i128; s.glue.len()]);
        let face_units = s.face_offsets().and(s.units.as_ref()).map(holonics_engine::field::unit_face::FaceUnits::of);
        Ok(TowerRun { cwords, glue_at: glue.device_ptr(), _cup: cup, _glue: glue, cg, gg, harmonics: s.harmonics, split: s.split, section: level_section(field.declaration.alphabet), pi: field.half_turn(), offsets, reach_a: reach(a, offsets.1), reach_b: reach(b, offsets.3), before, face_g, face_code: (0, 0, 0), face_read: Vec::new(), face_dr: Vec::new(), face_dbank: Vec::new(), face_extras: Vec::new(), face_units })
    }

    /// A batch's epochs staged as the level's field's regions (an epoch definite where its every place is, keyed where any is: unresolved
    /// and carrying class 0 where keyed and not definite), each region cut from its places' `news` by the host's `level_cut`; each fine
    /// place's epoch and harmonics, the epochs' fine offsets, the level's clocks uploaded as the cut gives them and its per-pass buffers.
    /// [realization; agent-inferred, November 14, the ring record §4] The level's ticks are each read's own ([`Resident::level_ticks`]): the
    /// news is the opening's comparison's face, which no mark enters (the host's `Constitution::level_news` reads `cavity_forward`), so a field that reads
    /// twice cuts its level once a batch and both reads stand on the cut.
    /// [the record of the two streams §11] A batch of passages read by two streams (`tr.before`; the host's `strand_level_cut`): each
    /// region's known stream is cut from its places' `news` where a one-sided stream can name a site, with `open_news` each place's
    /// expected news; an epoch's sites are its known sites; each site's epoch here is the one it reads (the epoch before its own, an
    /// open place's the one before the epoch of the place before it), and [`StrandTables`] hold the rest.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn tower_batch(&self, field: &Constitution, tr: &mut TowerRun<'c>, fine: &Staged<'c>, regions: usize, news: &[i64], open_news: Option<&[i64]>, expect: Option<&[(i128, i128)]>) -> Result<TowerBatch<'c>> {
        let s = field.scale.as_deref().ok_or(TowerError::Refused("a level's batch of a field without a level"))?;
        let coarse = &s.coarse;
        let cd = coarse.declaration;
        let h = tr.harmonics;
        let carried = vec![(0u32, 1u32 << 16)];
        let mut owned: Vec<(Vec<usize>, Vec<bool>, Vec<Option<Vec<(u32, u32)>>>)> = Vec::with_capacity(regions);
        let (mut epoch_of, mut harm, mut off, mut taus) = (Vec::with_capacity(fine.sites), Vec::with_capacity(fine.sites * h), Vec::new(), Vec::with_capacity(regions));
        // The strand batch's tables, and its regions' known places (the stage's own, taken off while the level's regions are staged).
        let heard: Vec<u32> = self.strand_heard.borrow().clone();
        let strand = tr.before.is_some();
        if strand && (heard.len() != regions || open_news.is_none()) {
            return Err(TowerError::Refused("a strand's level's batch without its regions' known places or their expected news"));
        }
        let (mut own, mut lo, mut hi, mut lo1, mut hi1, mut lo2, mut hi2): (Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>) = Default::default();
        let mut receipt_sites: Vec<u8> = Vec::new();
        let mut unit_face: Vec<(usize, Vec<usize>, Vec<usize>, usize)> = Vec::new();
        let d0 = field.declaration.width;
        let (mut face_terms, mut face_reads): (Vec<i64>, Vec<i32>) = (Vec::new(), Vec::new());
        // [`Scale::bank`] Each region's epochs' turns on the slow store's rings, from the level's clock.
        let fades: Vec<i32> = s.bank_offsets(d0).map_or(Vec::new(), |(_, bf, end)| s.glue[bf..end].to_vec());
        let mut bank_rot: Vec<i64> = Vec::new();
        // [the lead, November 27] Every strand region's cut, on the host's threads (each region's own function of its news and classes, so
        // the bits are the host's), the level's founded units over the known stream's classes as the host cuts them ([`Scale::units`]).
        let mut strand_cuts: Vec<Option<holonics_engine::field::StrandCut>> = if strand {
            use rayon::prelude::*;
            let open_news = open_news.ok_or(TowerError::Refused("a strand's level without its expected news"))?;
            let (section, pi, alphabet) = (tr.section, tr.pi, field.declaration.alphabet);
            let (region_off, classes, heard_) = (&fine.region_off[..], &fine.classes[..], &heard[..]);
            (0..regions)
                .into_par_iter()
                .map(|r| {
                    let (first, end) = (region_off[r] as usize, region_off[r + 1] as usize);
                    let n = heard_[r] as usize;
                    if end - first != 2 * n {
                        return Err(TowerError::Refused("a strand staged as other than its known sites and as many open places"));
                    }
                    let known_classes: Vec<usize> = classes[first..first + n].iter().map(|&c| c as usize).collect();
                    strand_level_cut_units(&news[first..first + n], &open_news[first..first + n], s.units.as_ref().map(|u| (u, known_classes.as_slice(), alphabet, expect.map(|e| &e[first..first + n]))), section, h, pi).map(Some)
                })
                .collect::<Result<Vec<_>>>()?
        } else {
            Vec::new()
        };
        for r in 0..regions {
            let (first, end) = (fine.region_off[r] as usize, fine.region_off[r + 1] as usize);
            if strand {
                let n = heard[r] as usize;
                let sc = strand_cuts[r].take().ok_or(TowerError::Refused("a strand region's cut taken twice"))?;
                let base = off.len() as u32;
                if s.face.is_some() {
                    unit_face.push((base as usize, sc.cut.anchors.clone(), fine.classes[first..first + n].iter().map(|&c| c as usize).collect(), first));
                }
                let epochs = sc.cut.anchors.len();
                let ends = |j: usize| sc.cut.anchors.get(j + 1).copied().unwrap_or(n);
                for j in 0..epochs {
                    off.push((first + sc.cut.anchors[j]) as u32);
                    lo.push((first + sc.cut.anchors[j]) as u32);
                    hi.push((first + ends(j)) as u32);
                    if j + 1 < epochs {
                        // The sites that read epoch `j`: the known sites of epoch `j + 1`, and the open places whose place before stands in it.
                        lo1.push((first + sc.cut.anchors[j + 1]) as u32);
                        hi1.push((first + ends(j + 1)) as u32);
                        lo2.push((first + n + sc.cut.anchors[j + 1] + 1) as u32);
                        hi2.push((first + n + (ends(j + 1) + 1).min(n)) as u32);
                    } else {
                        lo1.push(0);
                        hi1.push(0);
                        lo2.push(0);
                        hi2.push(0);
                    }
                }
                epoch_of.extend(sc.source.iter().map(|src| src.map_or(LEVEL_NONE, |j| base + j as u32)));
                receipt_sites.extend(sc.source.iter().enumerate().map(|(k, src)| u8::from(k >= n && src.is_some())));
                own.extend(sc.cut.epoch.iter().map(|&j| base + j as u32));
                own.extend(std::iter::repeat_n(LEVEL_NONE, n));
                harm.extend_from_slice(&sc.cut.harmonics);
                harm.extend_from_slice(&sc.open_harmonics);
                if s.strand {
                    let classes: Vec<usize> = fine.classes[first..first + n].iter().map(|&c| c as usize).collect();
                    face_terms.extend(strand_face_terms(field, &sc.cut, h));
                    face_terms.extend(std::iter::repeat_n(0i64, n * h));
                    face_reads.extend(strand_face_reads(field, &classes)?);
                    face_reads.extend(std::iter::repeat_n(0i32, n * d0));
                }
                if !s.bank.is_empty() {
                    bank_rot.extend(bank_rotations(field, &s.bank, &fades, &sc.cut.tau)?);
                }
                taus.push(sc.cut.tau);
                owned.push((vec![0usize; epochs], vec![false; epochs], vec![None; epochs]));
                continue;
            }
            // the store's cut reads the written classes alone (the host's `scale_forward`): an open place's class reads outside the alphabet
            let region_classes: Vec<usize> = (first..end).map(|t| if fine.definite[t] != 0 { fine.classes[t] as usize } else { field.declaration.alphabet }).collect();
            let cut = level_cut_units(&news[first..end], s.units.as_ref().map(|u| (u, region_classes.as_slice(), field.declaration.alphabet, expect.map(|e| &e[first..end]))), tr.section, h, tr.pi, false)?;
            let base = off.len() as u32;
            let epochs = cut.anchors.len();
            let (mut unres, mut faces) = (Vec::with_capacity(epochs), Vec::with_capacity(epochs));
            for j in 0..epochs {
                let span = first + cut.anchors[j]..first + cut.anchors.get(j + 1).copied().unwrap_or(end - first);
                off.push(span.start as u32);
                let definite = span.clone().all(|t| fine.definite[t] != 0);
                let keyed = span.clone().any(|t| fine.unresolved[t] == 0 || fine.mix_off[t + 1] != fine.mix_off[t]);
                unres.push(!definite);
                faces.push((keyed && !definite).then(|| carried.clone()));
            }
            epoch_of.extend(cut.epoch.iter().map(|&j| base + j as u32));
            harm.extend_from_slice(&cut.harmonics);
            if !s.bank.is_empty() {
                bank_rot.extend(bank_rotations(field, &s.bank, &fades, &cut.tau)?);
            }
            if s.strand {
                // [`Scale::strand`] On a passage read by one stream an open place's symbol is unwritten and adds nothing.
                let shown: Vec<usize> = (first..end).map(|t| if fine.unresolved[t] != 0 { 0 } else { fine.classes[t] as usize }).collect();
                let mut reads = strand_face_reads(field, &shown)?;
                for k in (0..end - first).filter(|&k| fine.unresolved[first + k] != 0) {
                    reads[k * d0..(k + 1) * d0].fill(0);
                }
                face_terms.extend(strand_face_terms(field, &cut, h));
                face_reads.extend(reads);
            }
            taus.push(cut.tau);
            owned.push((vec![0usize; epochs], unres, faces));
        }
        off.push(fine.sites as u32);
        let pregions: Vec<Region> = owned.iter().map(|(c, u, f)| Region { acts: None, classes: c, unresolved: u, faces: if f.iter().any(Option::is_some) { f } else { &[] }, locked: &[], echo: &[], domain: None, port: None, before: false, strand: false, past: false, second: false, targets: None, stretches: None }).collect();
        // (the level's regions are epochs, no passage read by two streams: the fine batch's known places stand aside while they are staged)
        let fine_heard = std::mem::take(&mut *self.strand_heard.borrow_mut());
        let staged = self.stage(&pregions, cd.alphabet, cd.width, &cd, &mut tr.cwords);
        *self.strand_heard.borrow_mut() = fine_heard;
        let st = staged?;
        let (sites, m2, n) = (st.sites, 2 * cd.complex(), cd.modes);
        let trips = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(sites.max(1))).map_err(device)?;
        tr.cwords.trips = trips.device_ptr();
        // The level carries no moments: its values and probes read zero there.
        let moment = self.timed(Kind::Alloc, || self.take_zeroed::<i64>((sites * m2).max(1))).map_err(device)?;
        tr.cwords.moment = moment.device_ptr();
        let pr = self.timed(Kind::Alloc, || self.take::<i64>((sites * m2).max(1))).map_err(device)?;
        tr.cwords.pr = pr.device_ptr();
        // The level's clock (the host's `level_paces`): every turned head on the news between the epochs' anchors, uploaded as the cut
        // gives it; the frames and the skins' addresses then follow by the fine field's own laws on the level's strand.
        let paced = cd.paced_heads();
        let one = 1i64 << PACE_BITS;
        let (mut kappa, mut tau, mut plain) = (Vec::with_capacity(paced * sites), Vec::with_capacity(paced * sites), Vec::with_capacity(paced * regions));
        for _ in 0..paced {
            for t in &taus {
                tau.extend_from_slice(t);
                kappa.extend((0..t.len()).map(|j| if j == 0 { one } else { t[j] - t[j - 1] }));
            }
            plain.extend(taus.iter().map(|t| u8::from((1..t.len()).all(|j| t[j] - t[j - 1] == one))));
        }
        let up64 = |v: &[i64]| self.timed(Kind::Copy, || self.take_up(if v.is_empty() { &[0i64][..] } else { v })).map_err(device);
        let alloc64 = |len: usize| self.timed(Kind::Alloc, || self.take::<i64>(len.max(1))).map_err(device);
        let clocks = vec![up64(&kappa)?, up64(&tau)?, up64(&tau)?, self.timed(Kind::Alloc, || self.take::<i64>((2 * paced * sites * n).max(1))).map_err(device)?];
        let plain = self.timed(Kind::Copy, || self.take_up(if plain.is_empty() { &[0u8][..] } else { &plain[..] })).map_err(device)?;
        tr.cwords.kappa = clocks[0].device_ptr();
        tr.cwords.tau = clocks[1].device_ptr();
        tr.cwords.sigma = clocks[2].device_ptr();
        tr.cwords.pframe = clocks[3].device_ptr();
        tr.cwords.plain = plain.device_ptr();
        // The level's own stores of its clock, as the fine batch keeps them for its own (`skin_fill` fills the pairs' and the crowds' skins at
        // each tick, `clock_fill` the near phases and skins and the crowd edges' far skins once the clock is set).
        let saddr = alloc64(3 * paced * n * sites)?;
        tr.cwords.saddr = saddr.device_ptr();
        let alloc32 = |len: usize| self.timed(Kind::Alloc, || self.take::<u32>(len.max(1))).map_err(device);
        let mut stores = Vec::new();
        if paced > 0 {
            stores.push(alloc32(paced * st.skin_entries * n)?);
            stores.push(alloc32(paced * sites * tr.cwords.slots as usize * n)?);
            (tr.cwords.skin, tr.cwords.cskin) = (stores[0].device_ptr(), stores[1].device_ptr());
        } else {
            (tr.cwords.skin, tr.cwords.cskin) = (0, 0);
        }
        let tm = cd.moment_modes();
        if paced > 0 && tm > 0 {
            let near = tm * sites * CLOCK_NEAR;
            stores.push(alloc32(2 * near)?);
            stores.push(alloc32(near)?);
            (tr.cwords.mphase, tr.cwords.mskin) = (stores[2].device_ptr(), stores[3].device_ptr());
        } else {
            (tr.cwords.mphase, tr.cwords.mskin) = (0, 0);
        }
        if paced > 0 {
            self.launch("field_skin_addresses", Self::cells((paced * n * sites) as u64), THREADS, &mut [arg(&mut tr.cwords)])?;
            self.launch("field_pframes", Self::cells((paced * sites * n) as u64), THREADS, &mut [arg(&mut tr.cwords)])?;
            self.clock_fill(coarse, &tr.cwords, sites)?;
        }
        let split_read = self.timed(Kind::Alloc, || self.take::<i32>((fine.sites * d0).max(1))).map_err(device)?;
        let split_scale = self.timed(Kind::Alloc, || self.take::<i128>((fine.sites * field.declaration.lanes).max(1))).map_err(device)?;
        let restricted = alloc64(sites * h * d0)?;
        let read1 = self.timed(Kind::Alloc, || self.take::<i32>((sites * cd.width).max(1))).map_err(device)?;
        let scale1 = self.timed(Kind::Alloc, || self.take::<i128>((sites * cd.lanes).max(1))).map_err(device)?;
        let pad = alloc64(sites * h * d0)?;
        let epoch = self.timed(Kind::Copy, || self.take_up(if epoch_of.is_empty() { &[0u32][..] } else { &epoch_of[..] })).map_err(device)?;
        let harmonics = up64(&harm)?;
        let off = self.timed(Kind::Copy, || self.take_up(&off)).map_err(device)?;
        let strand = if strand {
            let up32 = |v: &[u32]| self.timed(Kind::Copy, || self.take_up(if v.is_empty() { &[0u32][..] } else { v })).map_err(device);
            Some(StrandTables { own: up32(&own)?, lo: up32(&lo)?, hi: up32(&hi)?, lo1: up32(&lo1)?, hi1: up32(&hi1)?, lo2: up32(&lo2)?, hi2: up32(&hi2)? })
        } else {
            None
        };
        let receipt = if strand.is_some() && s.receipt {
            let mask = self.timed(Kind::Copy, || self.take_up(if receipt_sites.is_empty() { &[0u8][..] } else { &receipt_sites[..] })).map_err(device)?;
            let own_dx = self.timed(Kind::Alloc, || self.take_zeroed::<i64>((fine.sites * d0).max(1))).map_err(device)?;
            Some((mask, own_dx))
        } else {
            None
        };
        let face = if s.strand {
            let terms = up64(&face_terms)?;
            let reads = self.timed(Kind::Copy, || self.take_up(if face_reads.is_empty() { &[0i32][..] } else { &face_reads[..] })).map_err(device)?;
            Some((terms, reads))
        } else {
            None
        };
        let bank = if s.bank.is_empty() {
            None
        } else {
            let r = s.bank.len();
            let rot = up64(&bank_rot)?;
            let read = self.timed(Kind::Alloc, || self.take::<i32>((sites * 2 * r * cd.width).max(1))).map_err(device)?;
            let scale = self.timed(Kind::Alloc, || self.take::<i128>((sites * 2 * r).max(1))).map_err(device)?;
            Some(BankBuffers { rot, read, scale })
        };
        Ok(TowerBatch { st, ticks: Vec::new(), _trips: trips, _moment: moment, pr, _clocks: clocks, _plain: plain, split_read, split_scale, restricted, read1, scale1, pad, epoch, harmonics, off, _saddr: saddr, _stores: stores, strand, receipt, face, bank, unit_face })
    }

    /// A read's own ticks on a batch's level ([`Resident::tower_batch`]): every tick kept where the read keeps the fine field's, and the shares
    /// stored where it stores them, taken as [`Resident::tick`] takes the fine field's.
    pub(crate) fn level_ticks(&self, field: &Constitution, tb: &TowerBatch<'c>, regions: usize, stored: bool, returning: bool, kept: bool) -> Result<Vec<Tick<'c>>> {
        let s = field.scale.as_deref().ok_or(TowerError::Refused("a level's ticks of a field without a level"))?;
        (0..if kept { s.coarse.declaration.ticks } else { 1 }).map(|_| self.tick(tb.st.sites, tb.st.pairs, regions, &s.coarse, stored, returning, true)).collect()
    }

    /// The level's forward at the split (the host's `scale_forward`): the fine faces read, each epoch's harmonics of its places' reads
    /// restricted through `A`, the level's ticks, and the prolongation, each place reading its epoch's harmonic blocks at its own phase,
    /// added back into the fine faces.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn tower_forward(&self, field: &Constitution, words: &mut Words, tr: &mut TowerRun<'c>, tb: &TowerBatch<'c>, regions: usize, stored: bool, returning: bool, kept: bool) -> Result<()> {
        let s = field.scale.as_deref().ok_or(TowerError::Refused("a level's forward of a field without a level"))?;
        let (d0, d1, h) = (field.declaration.width, s.coarse.declaration.width, tr.harmonics);
        let (a, ab, b, bb, _) = tr.offsets;
        let epochs = tb.st.sites;
        self.chart(words, words.x, &tb.split_read, &tb.split_scale, false)?;
        let (mut src, mut hp, mut op, mut e64, mut h32, mut w32, mut dst) = (tb.split_read.device_ptr(), tb.harmonics.device_ptr(), tb.off.device_ptr(), epochs as u64, h as u32, d0 as u32, tb.restricted.device_ptr());
        // [the record of the two streams §11] A strand's level: the restriction over each epoch's known sites, and below the epoch before
        // through `B⁻` (the host's `scale_forward_before`).
        let (b, bb, reach_b) = match (tr.before, tb.strand.as_ref()) {
            (Some((b2, bb2, reach2)), Some(tables)) => {
                let (mut lo, mut hi, mut none2a, mut none2b) = (tables.lo.device_ptr(), tables.hi.device_ptr(), 0u64, 0u64);
                // [`Scale::strand`] The strand face: each known site's symbol word on its terms from the epoch's site.
                if let Some((terms, reads)) = tb.face.as_ref() {
                    (src, hp) = (reads.device_ptr(), terms.device_ptr());
                }
                self.launch("field_level_chart32_spans", Self::cells((epochs * h * d0) as u64), THREADS, &mut [arg(words), arg(&mut src), arg(&mut hp), arg(&mut lo), arg(&mut hi), arg(&mut none2a), arg(&mut none2b), arg(&mut e64), arg(&mut h32), arg(&mut w32), arg(&mut dst)])?;
                (b2, bb2, reach2)
            }
            (None, None) => {
                // [`Scale::strand`] The strand face: each known place's symbol word on its terms from the epoch's site.
                if let Some((terms, reads)) = tb.face.as_ref() {
                    (src, hp) = (reads.device_ptr(), terms.device_ptr());
                }
                self.launch("field_level_chart32", Self::cells((epochs * h * d0) as u64), THREADS, &mut [arg(words), arg(&mut src), arg(&mut hp), arg(&mut op), arg(&mut e64), arg(&mut h32), arg(&mut w32), arg(&mut dst)])?;
                (b, bb, tr.reach_b)
            }
            _ => return Err(TowerError::Refused("a strand's level's run and its batch's tables stand together")),
        };
        let mut gwords = tr.cwords;
        gwords.theta = tr.glue_at;
        self.affine("field_affine_x64", &mut gwords, a as u64, ab as u64, tr.reach_a, d1, h * d0, tb.restricted.device_ptr(), h * d0, tr.cwords.x, d1, 0, false)?;
        // [`Scale::bank`] The slow store, charged by each epoch's restricted state before the level's ticks, and its read.
        if let Some(bk) = tb.bank.as_ref() {
            let (r, w) = (s.bank.len(), 2 * s.bank.len() * d1);
            let cells = (epochs * d1) as u64;
            let x1c = self.timed(Kind::Alloc, || self.take_zeroed::<i64>((cells as usize).max(1))).map_err(device)?;
            let (mut p, mut q, mut c) = (tr.cwords.x, x1c.device_ptr(), cells);
            self.launch("field_add", Self::cells(cells), THREADS, &mut [arg(words), arg(&mut p), arg(&mut q), arg(&mut c)])?;
            let mem = self.timed(Kind::Alloc, || self.take::<i64>((epochs * w).max(1))).map_err(device)?;
            let (mut rp, mut xp, mut r32, mut d32, mut e64, mut mp) = (bk.rot.device_ptr(), x1c.device_ptr(), r as u32, d1 as u32, epochs as u64, mem.device_ptr());
            self.launch("field_level_bank_scan", Self::cells((r * d1) as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut xp), arg(&mut r32), arg(&mut d32), arg(&mut e64), arg(&mut mp)])?;
            let mut bw = tr.cwords;
            (bw.d, bw.lanes) = (w as u32, (2 * r) as u32);
            self.chart(&mut bw, mem.device_ptr(), &bk.read, &bk.scale, false)?;
        }
        for k in 0..s.coarse.declaration.ticks {
            self.tick_forward(&s.coarse, &mut tr.cwords, &tb.ticks, k, kept, stored, false, false, returning, tb.pr.device_ptr(), epochs, tb.st.pairs, regions)?;
        }
        let x1 = tr.cwords.x;
        self.chart(&mut tr.cwords, x1, &tb.read1, &tb.scale1, false)?;
        // [`Scale::rowless`] the row out and no receipt: nothing reads the prolongation, so it is not formed
        if s.rowless && tb.receipt.is_none() {
            return Ok(());
        }
        let mut gwords = tr.cwords;
        gwords.theta = tr.glue_at;
        self.affine("field_affine_x32", &mut gwords, b as u64, bb as u64, reach_b, h * d0, d1, tb.read1.device_ptr(), d1, tb.pad.device_ptr(), h * d0, 0, false)?;
        // [`Scale::bank`] The slow store's read through `B_bank`, added into each epoch's harmonic blocks.
        if let (Some(bk), Some((bko, bf, _))) = (tb.bank.as_ref(), s.bank_offsets(d0)) {
            let w = 2 * s.bank.len() * d1;
            let reach_k = s.glue[bko..bf].iter().map(|v| v.unsigned_abs() as u64).max().unwrap_or(0);
            self.affine("field_affine_x32", &mut gwords, bko as u64, u64::MAX, reach_k, h * d0, w, bk.read.device_ptr(), w, tb.pad.device_ptr(), h * d0, tb.pad.device_ptr(), false)?;
        }
        if let (Some((mask, own_dx)), true) = (tb.receipt.as_ref(), returning) {
            self.level_receipt(field, words, tb, mask, own_dx, h)?;
        }
        // [`Scale::rowless`] the row out: no fine site reads the prolongation
        if s.rowless {
            return Ok(());
        }
        let (mut vp, mut hp, mut ep, mut h32, mut w32, mut dst, mut add) = (tb.pad.device_ptr(), tb.harmonics.device_ptr(), tb.epoch.device_ptr(), h as u32, d0 as u32, words.x, 1u32);
        self.launch("field_level_unchart", Self::cells((tb_fine_sites(words) * d0) as u64), THREADS, &mut [arg(words), arg(&mut vp), arg(&mut hp), arg(&mut ep), arg(&mut h32), arg(&mut w32), arg(&mut dst), arg(&mut add)])
    }

    /// [realization; the lead, November 23] **The level's receipt on the card** (the host's `scale_forward_before` and `scale_return_before`
    /// under `Scale::receipt`): each prolonged row alone (`field_level_unchart` into its own buffer), read through the opening's reader at the
    /// masked open places (the chart, the opening's lift, the tied face at temperature one), compared with the staged class there (an open
    /// place's is its target) at unit gain, and carried back through the encoding, the opening's block and the chart's adjoint into `own_dx`,
    /// the reader taking none; the reverse joins `own_dx` with the places' covectors on the level's route alone.
    fn level_receipt(&self, field: &Constitution, words: &mut Words, tb: &TowerBatch<'c>, mask: &Pooled<'c, u8>, own_dx: &Pooled<'c, i64>, h: usize) -> Result<()> {
        let d = field.declaration;
        let (dw, a, lanes) = (d.width, d.alphabet, d.lanes);
        let sites = tb_fine_sites(words);
        let l = field.layout();
        let alloc64 = |len: usize| self.timed(Kind::Alloc, || self.take::<i64>(len.max(1))).map_err(device);
        let rows = alloc64(sites * dw)?;
        let (mut vp, mut hp, mut ep, mut h32, mut w32, mut dst, mut add) = (tb.pad.device_ptr(), tb.harmonics.device_ptr(), tb.epoch.device_ptr(), h as u32, dw as u32, rows.device_ptr(), 0u32);
        self.launch("field_level_unchart", Self::cells((sites * dw) as u64), THREADS, &mut [arg(words), arg(&mut vp), arg(&mut hp), arg(&mut ep), arg(&mut h32), arg(&mut w32), arg(&mut dst), arg(&mut add)])?;
        let mut cw = *words;
        cw.unresolved = mask.device_ptr();
        let read = self.timed(Kind::Alloc, || self.take::<i32>((sites * dw).max(1))).map_err(device)?;
        let scale = self.timed(Kind::Alloc, || self.take::<i128>((sites * lanes).max(1))).map_err(device)?;
        self.chart(&mut cw, rows.device_ptr(), &read, &scale, true)?;
        let reach = field.theta[l.opening..l.opening + dw * dw].iter().map(|v| v.unsigned_abs() as u64).max().unwrap_or(0);
        let lift = alloc64(sites * dw)?;
        self.affine("field_affine_x32", &mut cw, l.opening as u64, l.opening_bias as u64, reach, dw, dw, read.device_ptr(), dw, lift.device_ptr(), dw, 0, true)?;
        let z = alloc64(sites * a)?;
        {
            let (mut enc, mut cb, mut yp, mut zp) = (cw.enc, cw.read_bias, lift.device_ptr(), z.device_ptr());
            self.launch("field_tied_face_tiled", Self::map_grid(a, sites), THREADS, &mut [arg(&mut cw), arg(&mut enc), arg(&mut cb), arg(&mut yp), arg(&mut zp)])?;
        }
        let masses = self.timed(Kind::Alloc, || self.take::<u64>((sites * a).max(1))).map_err(device)?;
        let totals = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
        let (mut zp, mut mp, mut tp) = (z.device_ptr(), masses.device_ptr(), totals.device_ptr());
        self.launch("field_face", Self::warps(sites as u64), THREADS, &mut [arg(&mut cw), arg(&mut zp), arg(&mut mp), arg(&mut tp)])?;
        let dz = alloc64(sites * a)?;
        let (mut mp, mut tp, mut dzp) = (masses.device_ptr(), totals.device_ptr(), dz.device_ptr());
        self.launch("field_face_covector", Self::cells((sites * a) as u64), THREADS, &mut [arg(&mut cw), arg(&mut mp), arg(&mut tp), arg(&mut dzp)])?;
        let dy = alloc64(sites * dw)?;
        {
            let (mut enc, mut dzp, mut dyp) = (cw.enc, dz.device_ptr(), dy.device_ptr());
            self.launch("field_tied_back_y_tiled", Self::map_grid(dw, sites), THREADS, &mut [arg(&mut cw), arg(&mut enc), arg(&mut dzp), arg(&mut dyp)])?;
        }
        let dr = alloc64(sites * dw)?;
        self.transposed(&mut cw, l.opening as u64, dw, dw, dy.device_ptr(), dw, dr.device_ptr(), false, true)?;
        self.ratio_adjoint(&mut cw, read.device_ptr(), scale.device_ptr(), dr.device_ptr(), 0, own_dx.device_ptr(), true)
    }

    /// The level's reverse at the split (the host's `scale_return`): `back.dx`, the covector of the fine faces after the prolongation,
    /// carried through the prolongation, the level's ticks and the restriction into the covector of the fine faces before it; the
    /// level's and the glue's covectors added into their own buffers. The cut is data and takes nothing.
    /// [the lead, November 28, the review's step 2] **The level's face beside the card** (`Scale::face`): the level's read after its
    /// ticks fetched to the host, and the engine's own `face_read` run there on every compared epoch of the batch's strand regions,
    /// its covector summed into the run's glue covector on the host where the run returns and its reading summed beside.
    pub(crate) fn unit_face_host(&self, field: &Constitution, tr: &mut TowerRun<'c>, tb: &TowerBatch<'c>) -> Result<()> {
        let Some(s) = field.scale.as_deref() else { return Ok(()) };
        let (Some(off), Some(fu)) = (s.face_offsets(), tr.face_units.as_ref()) else { return Ok(()) };
        if tb.unit_face.is_empty() {
            return Ok(());
        }
        let d1 = s.coarse.declaration.width;
        let epochs = tb.unit_face.iter().map(|(b, a, _, _)| b + a.len()).max().unwrap_or(0);
        let card = self.card;
        let read: Vec<i32> = self.timed(Kind::Copy, || card.fetch_range(&tb.read1, 0, epochs * d1)).map_err(device)?;
        // [`Scale::face_bank`] the face reads the slow store's read too, through `B_face`
        let w = 2 * s.bank.len() * d1;
        let bank_read: Vec<i32> = match (s.face_bank_at(), tb.bank.as_ref()) {
            (Some(_), Some(bk)) => self.timed(Kind::Copy, || card.fetch_range(&bk.read, 0, epochs * w)).map_err(device)?,
            _ => Vec::new(),
        };
        let read = match s.face_bank_at() {
            Some(fb) if !bank_read.is_empty() => holonics_engine::field::face_bank_read(&s.glue, fb, d1, w, &read, &bank_read),
            _ => read,
        };
        let alphabet = field.declaration.alphabet;
        let jobs: Vec<(usize, Option<usize>)> = tb
            .unit_face
            .iter()
            .flat_map(|(base, anchors, classes, _)| holonics_engine::field::unit_face::compared_epochs(anchors, classes, alphabet, fu).into_iter().map(move |(j, t)| (base + j, t)))
            .collect();
        // [`Scale::face_count`] each strand region's count terms by its epochs, on the host's threads (the engine's own
        // `strand_count_terms`), and each job's in the jobs' order
        use rayon::prelude::*;
        let terms: Vec<Vec<Vec<holonics_engine::field::unit_count::CountTerm>>> = match s.count_at() {
            Some(k) => tb.unit_face.par_iter().map(|(_, anchors, classes, _)| holonics_engine::field::unit_count::strand_count_terms(field, &s.glue, &off, k, fu, anchors, classes, alphabet)).collect(),
            None => Vec::new(),
        };
        let job_terms: Vec<&[holonics_engine::field::unit_count::CountTerm]> = if terms.is_empty() {
            Vec::new()
        } else {
            tb.unit_face
                .iter()
                .zip(&terms)
                .flat_map(|((_, anchors, classes, _), t)| holonics_engine::field::unit_face::compared_epochs(anchors, classes, alphabet, fu).into_iter().map(move |(j, _)| &t[j][..]))
                .collect()
        };
        let extras: Vec<Vec<(usize, i64)>> = job_terms.iter().map(|t| holonics_engine::field::unit_count::count_extras(t)).collect();
        // [the lead, November 28] The batch's realization of the face (`face_batch`): the epochs' faces on the host's threads, then each
        // residue's row on a thread of its own; bit for bit the epochs' single reads. The face keeps its own comparison where the level joins
        // her face (`unit_join_host`); the level's read is kept for the join.
        // [step (a)] Where the face's covector reaches the level's own loci, its covector on the level's read, each compared epoch's,
        // from the face the batch read (`face_batch_full`, November 29: each epoch's face is read once).
        let through = s.face_through && tr.face_g.is_some();
        let ((code, n, esc), shares, backs) = holonics_engine::field::unit_face::face_batch_full(field, &s.glue, &off, d1, &read, &jobs, fu, tr.face_g.as_deref_mut(), &extras, through);
        if let (Some(k), Some(g)) = (s.count_at(), tr.face_g.as_deref_mut()) {
            let kappa = holonics_engine::field::unit_count::count_kappa(field, &s.glue[k..k + holonics_engine::field::unit_count::COUNT_OCTAVES]);
            for (t, sh) in job_terms.iter().zip(&shares) {
                holonics_engine::field::unit_count::count_return(field, t, sh, &off, fu, &kappa, k, g);
            }
        }
        tr.face_extras = terms.iter().map(|by| by.iter().map(|t| holonics_engine::field::unit_count::count_extras(t)).collect()).collect();
        if through {
            let mut dr = vec![0i64; tb.st.sites.max(epochs) * d1];
            for (&(e, _), back) in jobs.iter().zip(backs.chunks_exact(d1)) {
                for (slot, &v) in dr[e * d1..(e + 1) * d1].iter_mut().zip(back) {
                    *slot += v;
                }
            }
            // [`Scale::face_bank`] through `B_face`: its covector into the run's glue covector, and the slow store's read's
            if let (Some(fb), false) = (s.face_bank_at(), bank_read.is_empty()) {
                let g = tr.face_g.as_mut().ok_or(TowerError::Refused("a face's bank returned with no glue covector"))?;
                tr.face_dbank = holonics_engine::field::face_bank_back(&s.glue, fb, d1, w, &dr[..epochs * d1], &bank_read, &mut g[fb..fb + d1 * w])?;
            }
            tr.face_dr = dr;
        }
        tr.face_read = read;
        tr.face_code.0 += code;
        tr.face_code.1 += n;
        tr.face_code.2 += esc;
        Ok(())
    }

    /// [the review's step 3; the formal thread's laws of November 28 18:32 and 18:54 UTC] **The level's join beside the card** (`Scale::join`):
    /// once her faces stand, each strand region's places read whole (`masses`, `totals`, the batch's sites), the engine's own `strand_join`
    /// run there on the level's read the forward formed. Returns each joined site's covector row (the joined face against its letter, set
    /// over her own covector there), its share at its letter and its joined face (what a reading of the site reads); the exponent's
    /// covector is added into the run's glue covector where it returns. A place whose exponent is zero is her own and is set over by
    /// nothing.
    #[allow(clippy::type_complexity)]
    pub(crate) fn unit_join_host(&self, field: &Constitution, tr: &mut TowerRun<'c>, tb: &TowerBatch<'c>, masses: &[u64], totals: &[i128], classes: &[u32], unresolved: &[u8], staged: &[(u64, u64)]) -> Result<((Vec<u32>, Vec<i64>), Vec<(usize, (u128, u128))>, Vec<(usize, TowerFace)>)> {
        use rayon::prelude::*;
        let none = || ((Vec::new(), Vec::new()), Vec::new(), Vec::new());
        let Some(s) = field.scale.as_deref() else { return Ok(none()) };
        let (Some(off), Some(at), Some(fu)) = (s.face_offsets(), s.join_at(), tr.face_units.as_ref()) else { return Ok(none()) };
        if tb.unit_face.is_empty() || tr.face_read.is_empty() {
            return Ok(none());
        }
        let d1 = s.coarse.declaration.width;
        let a = field.declaration.alphabet;
        let trie = holonics_engine::field::unit_join::UnitTrie::of(fu, a);
        let read = &tr.face_read;
        // each strand region's open places: place i (from 1) at site first + n + i, compared with the class staged there unless its weight is zero
        let joins: Vec<(usize, usize, holonics_engine::field::unit_join::StrandJoin)> = tb
            .unit_face
            .par_iter()
            .enumerate()
            .map(|(q, (base, anchors, known, first))| {
                let n = known.len();
                let open = |i: usize| first + n + i;
                let compared = |i: usize| i > 0 && unresolved[open(i)] != 0;
                let targets: Vec<usize> = (0..n).map(|i| if compared(i) && staged[open(i)].0 != 0 { classes[open(i)] as usize } else { holonics_engine::field::UNCOMPARED }).collect();
                let tots: Vec<Option<u128>> = (0..n).map(|i| compared(i).then(|| totals[open(i)] as u128)).collect();
                let her = |i: usize, x: usize| u128::from(masses[open(i) * a + x]);
                (*first, n, holonics_engine::field::unit_join::strand_join(field, &s.glue, &off, at, d1, fu, &trie, anchors, known, &targets, &her, &tots, a, read, *base, tr.face_extras.get(q).map_or(&[][..], |v| &v[..])))
            })
            .collect();
        let (mut sites, mut rows, mut shares, mut faces) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (first, n, j) in &joins {
            for i in 0..*n {
                if let (Some(row), Some(p)) = (j.rows[i].as_ref(), j.share[i]) {
                    sites.push((first + n + i) as u32);
                    rows.extend_from_slice(row);
                    shares.push((first + n + i, p));
                }
                if let Some(f) = j.faces[i].as_ref() {
                    faces.push((first + n + i, f.clone()));
                }
            }
        }
        if let Some(g) = tr.face_g.as_mut() {
            for (_, _, j) in &joins {
                g[at] += j.slopes[0];
                g[at + 1] += j.slopes[1];
            }
        }
        Ok(((sites, rows), shares, faces))
    }

    /// [the run-time thread's build of November 29 23:04 UTC] **The unit bank beside the card** (`Scale::unit_bank`): once her faces stand,
    /// each strand region's places read whole (`masses`, `totals`), the engine's own `strand_bank` run there on the known stream's epochs.
    /// Returns what [`Self::unit_join_host`] returns, each banked site's covector row (set over her own), its share at its letter and its
    /// joined face; the bank's blocks' covector is added into the run's glue covector.
    #[allow(clippy::type_complexity)]
    pub(crate) fn unit_bank_host(&self, field: &Constitution, tr: &mut TowerRun<'c>, tb: &TowerBatch<'c>, masses: &[u64], totals: &[i128], classes: &[u32], unresolved: &[u8], staged: &[(u64, u64)]) -> Result<((Vec<u32>, Vec<i64>), Vec<(usize, (u128, u128))>, Vec<(usize, TowerFace)>)> {
        use rayon::prelude::*;
        let none = || ((Vec::new(), Vec::new()), Vec::new(), Vec::new());
        let Some(s) = field.scale.as_deref() else { return Ok(none()) };
        let (Some(off), Some(alpha), Some(u)) = (s.unit_bank_offsets(), s.unit_bank, s.units.as_ref()) else { return Ok(none()) };
        if tb.unit_face.is_empty() {
            return Ok(none());
        }
        let d1 = s.coarse.declaration.width;
        let a = field.declaration.alphabet;
        // [the run-time thread, November 30] The strands are cut into a share a thread, and each share sums its strands' covectors
        // into one (`strand_bank_into`: the drive's rows a strand's epochs return to, and one rest), so no strand returns a vector
        // of the bank's length. The sums are of integers on one grain with no release between them: the same bits in any cut.
        // Reason: the line's bank is 591,884 entries of 128 bits, 9.5 MB, of which a strand writes about 1,500 in the drive; a
        // section's 400 strands each returned it whole, and one thread summed them entry by entry.
        type Banked = (usize, usize, holonics_engine::field::unit_bank::StrandBank);
        let share = tb.unit_face.len().div_ceil(rayon::current_num_threads().max(1)).max(1);
        let mut parts: Vec<(Vec<Banked>, holonics_engine::field::unit_bank::BankCovector)> = tb
            .unit_face
            .par_chunks(share)
            .map(|strands| -> Result<(Vec<Banked>, holonics_engine::field::unit_bank::BankCovector)> {
                let mut sum = holonics_engine::field::unit_bank::BankCovector::of(&off, d1);
                let banks = strands
                    .iter()
                    .map(|(_, anchors, known, first)| -> Result<Banked> {
                        let n = known.len();
                        let open = |i: usize| first + n + i;
                        let compared = |i: usize| i > 0 && unresolved[open(i)] != 0;
                        let targets: Vec<usize> = (0..n).map(|i| if compared(i) && staged[open(i)].0 != 0 { classes[open(i)] as usize } else { holonics_engine::field::UNCOMPARED }).collect();
                        let tots: Vec<Option<u128>> = (0..n).map(|i| compared(i).then(|| totals[open(i)] as u128)).collect();
                        let her = |i: usize, x: usize| u128::from(masses[open(i) * a + x]);
                        let residues = holonics_engine::field::unit_bank::epoch_residues(u, known, anchors, a);
                        Ok((*first, n, holonics_engine::field::unit_bank::strand_bank_into(field, &s.glue, &off, d1, anchors, &residues, &targets, &her, &tots, alpha, &mut sum)?))
                    })
                    .collect::<Result<Vec<Banked>>>()?;
                Ok((banks, sum))
            })
            .collect::<Result<_>>()?;
        let (mut sites, mut rows, mut shares, mut faces) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (banks, _) in parts.iter_mut() {
            for (first, n, b) in banks.iter_mut() {
                for i in 0..*n {
                    if let (Some(row), Some(p)) = (b.rows[i].as_ref(), b.share[i]) {
                        sites.push((*first + *n + i) as u32);
                        rows.extend_from_slice(row);
                        shares.push((*first + *n + i, p));
                    }
                    // the joined face moves to the run: it is read nowhere else
                    if let Some(f) = b.faces[i].take() {
                        faces.push((*first + *n + i, f));
                    }
                }
            }
        }
        if let Some(g) = tr.face_g.as_mut() {
            for (_, sum) in &parts {
                sum.add_into(&mut g[off.drive[0]..]);
            }
        }
        Ok(((sites, rows), shares, faces))
    }

    pub(crate) fn tower_back(&self, field: &Constitution, words: &mut Words, tr: &mut TowerRun<'c>, tb: &TowerBatch<'c>, back: &Back<'c>, cb: &Back<'c>) -> Result<()> {
        let s = field.scale.as_deref().ok_or(TowerError::Refused("a level's reverse of a field without a level"))?;
        let d0 = field.declaration.width;
        // [the level's receipt] The places' covectors with the receipt's joined on the level's route alone (the fine path keeps `back.dx`);
        // [the lead, November 26] under `Scale::inside` the receipt's runs as a stream of its own that stops at the restriction's material.
        match tb.receipt.as_ref() {
            // [`Scale::rowless`] No fine site read the prolongation: no stream runs through her places; the receipt's stays in the level.
            Some((_, own_dx)) if s.rowless => self.level_stream_back(field, words, tr, tb, own_dx.device_ptr(), None, cb),
            None if s.rowless => Ok(()),
            Some((_, own_dx)) if s.inside => {
                self.level_stream_back(field, words, tr, tb, back.dx.device_ptr(), Some(back), cb)?;
                self.level_stream_back(field, words, tr, tb, own_dx.device_ptr(), None, cb)
            }
            Some((_, own_dx)) => {
                let cells = (tb_fine_sites(words) * d0) as u64;
                let sum = self.timed(Kind::Alloc, || self.take_zeroed::<i64>((cells as usize).max(1))).map_err(device)?;
                for from in [back.dx.device_ptr(), own_dx.device_ptr()] {
                    let (mut p, mut q, mut c) = (from, sum.device_ptr(), cells);
                    self.launch("field_add", Self::cells(cells), THREADS, &mut [arg(words), arg(&mut p), arg(&mut q), arg(&mut c)])?;
                }
                self.level_stream_back(field, words, tr, tb, sum.device_ptr(), Some(back), cb)
            }
            None => self.level_stream_back(field, words, tr, tb, back.dx.device_ptr(), Some(back), cb),
        }?;
        // [step (a), `Scale::face_through`] The face's own comparison, a stream of its own through the level's read, its ticks and its
        // restriction's material, stopping there (the host's `level_face_stream`).
        if s.face_through && !tr.face_dr.is_empty() {
            let (d1, h) = (s.coarse.declaration.width, tr.harmonics);
            let (a, ab, ..) = tr.offsets;
            let epochs = tb.st.sites;
            let cg = tr.cg.as_deref().ok_or(TowerError::Refused("a level's reverse without its levels' covectors"))?;
            let gg = tr.gg.as_deref().ok_or(TowerError::Refused("a level's reverse without its levels' covectors"))?;
            let dr = self.timed(Kind::Copy, || self.take_up(&tr.face_dr[..epochs * d1])).map_err(device)?;
            // [`Scale::face_bank`] the slow store's read's covector through the bank's lanes and reverse, joined after the ticks' reverse
            let banked = match (tb.bank.as_ref(), tr.face_dbank.is_empty()) {
                (Some(bk), false) => {
                    let (r, w) = (s.bank.len(), 2 * s.bank.len() * d1);
                    let dbr = self.timed(Kind::Copy, || self.take_up(&tr.face_dbank[..epochs * w])).map_err(device)?;
                    let dbank = self.timed(Kind::Alloc, || self.take::<i64>((epochs * w).max(1))).map_err(device)?;
                    let mut bw = tr.cwords;
                    (bw.d, bw.lanes) = (w as u32, (2 * r) as u32);
                    self.ratio_adjoint(&mut bw, bk.read.device_ptr(), bk.scale.device_ptr(), dbr.device_ptr(), 0, dbank.device_ptr(), false)?;
                    let dq = self.timed(Kind::Alloc, || self.take::<i128>((r * epochs * d1).max(1))).map_err(device)?;
                    let (mut rp, mut dp, mut r32, mut d32, mut e64, mut qp) = (bk.rot.device_ptr(), dbank.device_ptr(), r as u32, d1 as u32, epochs as u64, dq.device_ptr());
                    self.launch("field_level_bank_back", Self::cells((r * d1) as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut dp), arg(&mut r32), arg(&mut d32), arg(&mut e64), arg(&mut qp)])?;
                    Some((dq, r))
                }
                _ => None,
            };
            self.ratio_adjoint(&mut tr.cwords, tb.read1.device_ptr(), tb.scale1.device_ptr(), dr.device_ptr(), 0, cb.dx.device_ptr(), false)?;
            for (at, tick) in tb.ticks.iter().enumerate().rev() {
                self.tick_back(&s.coarse, &mut tr.cwords, tick, at, cg, cb, cb.dm.device_ptr(), epochs, false, &[])?;
            }
            if let Some((dq, r)) = banked {
                let (mut qp, mut r32, mut d32, mut e64, mut xp) = (dq.device_ptr(), r as u32, d1 as u32, epochs as u64, cb.dx.device_ptr());
                self.launch("field_level_bank_sum", Self::cells((epochs * d1) as u64), THREADS, &mut [arg(words), arg(&mut qp), arg(&mut r32), arg(&mut d32), arg(&mut e64), arg(&mut xp)])?;
            }
            self.outer_biased(&mut tr.cwords, gg, a as u64, ab as u64, d1, h * field.declaration.width, cb.dx.device_ptr(), d1, tb.restricted.device_ptr(), h * field.declaration.width, true, false)?;
        }
        Ok(())
    }

    /// One stream of the level's reverse ([`Resident::tower_back`]; the host's `level_stream_before`): the covector at `from` of the fine
    /// sites' states after the prolongation, through the prolongation, the level's ticks and the restriction, the level's and the glue's
    /// covectors added into their own buffers; where `push` is given, the restriction's adjoint returns it into `push.dx`.
    #[allow(clippy::too_many_arguments)]
    fn level_stream_back(&self, field: &Constitution, words: &mut Words, tr: &mut TowerRun<'c>, tb: &TowerBatch<'c>, from: u64, push: Option<&Back<'c>>, cb: &Back<'c>) -> Result<()> {
        let s = field.scale.as_deref().ok_or(TowerError::Refused("a level's reverse of a field without a level"))?;
        let (d0, d1, h) = (field.declaration.width, s.coarse.declaration.width, tr.harmonics);
        let (a, ab, b, bb, _) = tr.offsets;
        let epochs = tb.st.sites;
        let (cg, gg) = match (tr.cg.as_deref(), tr.gg.as_deref()) {
            (Some(cg), Some(gg)) => (cg, gg),
            _ => return Err(TowerError::Refused("a level's reverse without its levels' covectors")),
        };
        let (mut src, mut hp, mut op, mut e64, mut h32, mut w32, mut dst) = (from, tb.harmonics.device_ptr(), tb.off.device_ptr(), epochs as u64, h as u32, d0 as u32, tb.pad.device_ptr());
        // [the record of the two streams §11] A strand's level: an epoch's `δv⁻` is the chart of the covectors of the sites that read it (the
        // known sites of the epoch after it and the open places that stand in that epoch), through `B⁻`; the restriction returns to each
        // epoch's known sites alone (the host's `scale_return_before`).
        let (b, bb, own_epoch) = match (tr.before, tb.strand.as_ref()) {
            (Some((b2, bb2, _)), Some(tables)) => {
                let (mut lo1, mut hi1, mut lo2, mut hi2) = (tables.lo1.device_ptr(), tables.hi1.device_ptr(), tables.lo2.device_ptr(), tables.hi2.device_ptr());
                self.launch("field_level_chart64_spans", Self::cells((epochs * h * d0) as u64), THREADS, &mut [arg(words), arg(&mut src), arg(&mut hp), arg(&mut lo1), arg(&mut hi1), arg(&mut lo2), arg(&mut hi2), arg(&mut e64), arg(&mut h32), arg(&mut w32), arg(&mut dst)])?;
                (b2, bb2, tables.own.device_ptr())
            }
            (None, None) => {
                self.launch("field_level_chart64", Self::cells((epochs * h * d0) as u64), THREADS, &mut [arg(words), arg(&mut src), arg(&mut hp), arg(&mut op), arg(&mut e64), arg(&mut h32), arg(&mut w32), arg(&mut dst)])?;
                (b, bb, tb.epoch.device_ptr())
            }
            _ => return Err(TowerError::Refused("a strand's level's run and its batch's tables stand together")),
        };
        self.outer_biased(&mut tr.cwords, gg, b as u64, bb as u64, h * d0, d1, tb.pad.device_ptr(), h * d0, tb.read1.device_ptr(), d1, false, false)?;
        let mut gwords = tr.cwords;
        gwords.theta = tr.glue_at;
        // [`Scale::bank`] The slow store's block and each ring's part of the restricted states' covector through it.
        let banked = if let (Some(bk), Some((bko, _, _))) = (tb.bank.as_ref(), s.bank_offsets(d0)) {
            let (r, w) = (s.bank.len(), 2 * s.bank.len() * d1);
            self.outer_biased(&mut tr.cwords, gg, bko as u64, u64::MAX, h * d0, w, tb.pad.device_ptr(), h * d0, bk.read.device_ptr(), w, false, false)?;
            let dr = self.timed(Kind::Alloc, || self.take::<i64>((epochs * w).max(1))).map_err(device)?;
            self.transposed(&mut gwords, bko as u64, h * d0, w, tb.pad.device_ptr(), h * d0, dr.device_ptr(), false, false)?;
            let dbank = self.timed(Kind::Alloc, || self.take::<i64>((epochs * w).max(1))).map_err(device)?;
            let mut bw = tr.cwords;
            (bw.d, bw.lanes) = (w as u32, (2 * r) as u32);
            self.ratio_adjoint(&mut bw, bk.read.device_ptr(), bk.scale.device_ptr(), dr.device_ptr(), 0, dbank.device_ptr(), false)?;
            let dq = self.timed(Kind::Alloc, || self.take::<i128>((r * epochs * d1).max(1))).map_err(device)?;
            let (mut rp, mut dp, mut r32, mut d32, mut e64, mut qp) = (bk.rot.device_ptr(), dbank.device_ptr(), r as u32, d1 as u32, epochs as u64, dq.device_ptr());
            self.launch("field_level_bank_back", Self::cells((r * d1) as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut dp), arg(&mut r32), arg(&mut d32), arg(&mut e64), arg(&mut qp)])?;
            Some((dq, r))
        } else {
            None
        };
        self.transposed(&mut gwords, b as u64, h * d0, d1, tb.pad.device_ptr(), h * d0, cb.dr.device_ptr(), false, false)?;
        self.ratio_adjoint(&mut tr.cwords, tb.read1.device_ptr(), tb.scale1.device_ptr(), cb.dr.device_ptr(), 0, cb.dx.device_ptr(), false)?;
        // The level's ticks, in reverse.
        for (at, tick) in tb.ticks.iter().enumerate().rev() {
            self.tick_back(&s.coarse, &mut tr.cwords, tick, at, cg, cb, cb.dm.device_ptr(), epochs, false, &[])?;
        }
        // [`Scale::bank`] The slow store's part of the restricted states' covector, joined after the level's ticks' reverse.
        if let Some((dq, r)) = banked {
            let (mut qp, mut r32, mut d32, mut e64, mut xp) = (dq.device_ptr(), r as u32, d1 as u32, epochs as u64, cb.dx.device_ptr());
            self.launch("field_level_bank_sum", Self::cells((epochs * d1) as u64), THREADS, &mut [arg(words), arg(&mut qp), arg(&mut r32), arg(&mut d32), arg(&mut e64), arg(&mut xp)])?;
        }
        // The restriction: `δb_A`, `δA` and `δm = Aᵀ δx¹`, each place's part at its own phase through its read's adjoint into `δx`.
        self.outer_biased(&mut tr.cwords, gg, a as u64, ab as u64, d1, h * d0, cb.dx.device_ptr(), d1, tb.restricted.device_ptr(), h * d0, true, false)?;
        // [`Scale::strand`] The strand face reads the encoding as data: the restriction's covector stops at its own material.
        let Some(back) = push.filter(|_| !s.strand) else { return Ok(()) };
        let mut gwords = tr.cwords;
        gwords.theta = tr.glue_at;
        self.transposed(&mut gwords, a as u64, d1, h * d0, cb.dx.device_ptr(), d1, tb.pad.device_ptr(), false, false)?;
        let (mut vp, mut hp, mut ep, mut h32, mut w32, mut dst, mut add) = (tb.pad.device_ptr(), tb.harmonics.device_ptr(), own_epoch, h as u32, d0 as u32, back.dr.device_ptr(), 0u32);
        self.launch("field_level_unchart", Self::cells((tb_fine_sites(words) * d0) as u64), THREADS, &mut [arg(words), arg(&mut vp), arg(&mut hp), arg(&mut ep), arg(&mut h32), arg(&mut w32), arg(&mut dst), arg(&mut add)])?;
        self.ratio_adjoint(words, tb.split_read.device_ptr(), tb.split_scale.device_ptr(), back.dr.device_ptr(), back.dx.device_ptr(), back.dx.device_ptr(), false)
    }
}
