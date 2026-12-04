//! **The port a realization implements.**
//!
//! a region batch's faces and the covector over a section's regions, bit for bit the host's (`Host`); a realization that cannot
//! read a region refuses, never substitutes
//!
//! Kind: a schedule of the phases, no law of its own. Kernels: the card's `Resident` (`hnn/resident.rs`).
//! Lean: none.
//! Atlas: `tower.field-card-realization`, `tower.field-completion-covector`, `tower.field-deposit`, `tower.field-echo`,
//! `tower.field-open-row-pairs`, `tower.field-step-price`.
//! Records: `2026-11-01_THE_PROBLEM_IS_ONE_FIELD…`. The derivations' history is in the records; the items below keep their reasons.

#[allow(unused_imports)]
use crate::field::*;
#[allow(unused_imports)]
use rayon::prelude::*;

/// [definition] **A read's logits and its echoes** (§15.3): each unresolved
/// site's readout logits on `2^(−16)` bits (its cavity field where it carries an [`Echo`]) and every
/// site's echo `B_i` on `2^(−63)`: the mean over the heads and the consecutive ticks of the round
/// trip `Σ_j p_ji^(t) p_ij^(t+1)`, `j` reading `i` at one tick and `i` reading `j` at the next. That is
/// the reaction term of the cavity method (TAP's Onsager term, `Σ_j J_ij J_ji` at the order where the
/// read's currents are their shares' averages, the material's gains at the founding's identity): the
/// share of a site's own signal the contacts return to it within one read.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadLogits {
    pub logits: Vec<Option<Vec<i64>>>,
    pub echo: Vec<u64>,
}

/// [definition] **A realization of the field's read and return**: a
/// region's faces and the covector over a section's regions, bit for bit the host's
/// ([`Host`]). The card's realization is one such; a realization that cannot read a region
/// refuses, never substitutes.
pub trait Realization {
    fn read_and_return(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<i128>)>;
    /// [realization] **The training path's faces**: each region's open sites' masses at their classes with
    /// their totals, `(m_c, T)` (what [`compared`] reads of a face before a port, [`faces_at_class`]), and the covector, from one read and
    /// return. By default read off the whole faces; a realization that gathers them fetches those words alone. The same pairs either way.
    fn read_and_return_at_class(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<(u128, u128)>>>, Vec<i128>)> {
        let (faces, g) = self.read_and_return(field, regions)?;
        Ok((faces_at_class(&faces, regions), g))
    }
    /// [realization] **The training path with the opening's codes**: [`Realization::read_and_return_at_class`]
    /// and, where the field has the opening's lift, each region's opening code at every compared place ([`Constitution::opening_codes`]; empty without it).
    /// By default the codes are the host's; a realization that compares the opening in its own forward returns its own, the same words.
    #[allow(clippy::type_complexity)]
    fn read_and_return_opening(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<(u128, u128)>>>, Vec<i128>, Vec<Vec<Option<i64>>>)> {
        let (at_class, g) = self.read_and_return_at_class(field, regions)?;
        let codes = if field.declaration.opening { regions.par_iter().map(|r| field.opening_codes(r)).collect::<Result<_>>()? } else { Vec::new() };
        Ok((at_class, g, codes))
    }
    fn read_faces(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<Vec<Option<TowerFace>>>>;
    /// Each unresolved site's readout logits on `2^(−16)` bits ([`Constitution::logits`]), the release's read.
    fn read_logits(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<ReadLogits>>;
    /// The landmarks of `sites` in `region` ([`Constitution::landmarks`]), a reading of its last tick.
    fn read_landmarks(&mut self, field: &Constitution, region: &Region, question: usize, sites: &[usize], count: usize) -> Result<Vec<Vec<(usize, u64)>>>;
    /// The site pairs the realization's contact has met so far, where it counts them.
    fn met_pairs(&self) -> Option<u128> {
        None
    }
    /// **Each act's terms for the key's gain** from the last read and return on these
    /// regions ([`crate::field::fovea::FoveaRows::gain`], [`crate::field::fovea::SwitchRow`]), in the order the section read its acts. A
    /// realization that does not keep them refuses a field whose key carries its gain.
    fn switch_rows(&mut self, field: &Constitution, _regions: &[Region]) -> Result<Vec<crate::field::fovea::SwitchRow>> {
        if field.fovea.as_ref().is_some_and(|f| !f.gain.is_empty()) {
            return refuse("a realization that keeps no act's terms for the key's gain");
        }
        Ok(Vec::new())
    }
    /// [measurement] The realization's counters so far ([`RealizationCounters`]), where it keeps them: a reading for
    /// the receipts, which no law reads.
    fn counters(&self) -> Option<RealizationCounters> {
        None
    }
    /// A held read's rows by where their mass lies, summed over `regions` ([`Constitution::held_rows_all`]; each region's
    /// answer start in `questions`), a reading for the receipts.
    fn read_row_shares(&mut self, _field: &Constitution, _regions: &[Region], _questions: &[usize]) -> Result<Vec<HeldRows>> {
        refuse("a realization that cannot read its rows' shares")
    }
    /// The contact covector by where its pairs lie over `regions` ([`Constitution::covector_shares`]), a reading.
    fn read_covector_shares(&mut self, _field: &Constitution, _regions: &[Region]) -> Result<Vec<[u128; 2]>> {
        refuse("a realization that cannot read its covector's shares")
    }
    /// The held answer rows' currents by where they come from, region by region ([`Constitution::row_currents`]; each region's
    /// answer start in `questions`), a reading.
    fn read_row_currents(&mut self, _field: &Constitution, _regions: &[Region], _questions: &[usize], _returning: bool) -> Result<Vec<Vec<RowCurrent>>> {
        refuse("a realization that cannot read its rows' currents")
    }
    /// Each region's tick reads ([`Constitution::tick_reads`]), a reading.
    fn read_ticks(&mut self, _field: &Constitution, _regions: &[Region]) -> Result<Vec<Vec<TickRead>>> {
        refuse("a realization that cannot read its ticks")
    }
    /// [measurement] Each region's faces and, by stage ([`Constitution::tick_charts`]: each tick's opening,
    /// then after the last tick), the open sites' chart rows in site order (`D` words each), a reading.
    fn read_tick_charts(&mut self, _field: &Constitution, _regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i32>>>)> {
        refuse("a realization that cannot read its charts by stage")
    }
    /// [measurement] **Her tension where she writes**: for each region, a passage read by two streams, its open places' covector
    /// at each tick's reverse and pair chart `r̂′` by tick, with each place's code of its class, and the same two at the known stream's
    /// sites ([`Constitution::strand_tension`]; the currents, products and charts are left empty). A reading: no state changes.
    fn read_strand_tension(&mut self, _field: &Constitution, _regions: &[Region]) -> Result<Vec<CrossingTension>> {
        refuse("a realization that cannot read her tension")
    }
    /// [measurement] Each region's faces and, by
    /// stage ([`Constitution::tick_scales`]: each tick's opening, then after the last tick), the open sites' lane scales in site order (`L` each, the
    /// lanes' powers), a reading.
    fn read_tick_scales(&mut self, _field: &Constitution, _regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i128>>>)> {
        refuse("a realization that cannot read its lane powers by stage")
    }
    /// [measurement] Each region's faces, the open sites' charts by stage and their
    /// lane scales by stage ([`Realization::read_tick_charts`], [`Realization::read_tick_scales`]), a reading. By default the two reads run
    /// one after the other and their faces are checked equal; a realization whose forward keeps both returns them from one pass, the same bits.
    #[allow(clippy::type_complexity)]
    fn read_tick_charts_scales(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i32>>>, Vec<Vec<Vec<i128>>>)> {
        let (faces, charts) = self.read_tick_charts(field, regions)?;
        let (again, scales) = self.read_tick_scales(field, regions)?;
        if again != faces {
            return refuse("the charts' read and the lane powers' read gave two faces");
        }
        Ok((faces, charts, scales))
    }
    /// [measurement] The faces of `regions` ([`Realization::read_faces`]) and the carry circles' gates
    /// over their open sites ([`CarryGates`]), a reading. By default the faces are the realization's own read and the gates the host's
    /// ([`Constitution::carry_gates_of`]); a realization that holds the gates in its forward reads them from the same pass.
    fn read_faces_gated(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, CarryGates)> {
        let faces = self.read_faces(field, regions)?;
        let mut gates = CarryGates::new(field.declaration.carry);
        for region in regions {
            gates.add(&field.carry_gates_of(region)?);
        }
        Ok((faces, gates))
    }
    /// Each of `sites`' near field by offset in `region` ([`Constitution::near_offsets`]), a reading.
    fn read_near_offsets(&mut self, _field: &Constitution, _region: &Region, _sites: &[usize]) -> Result<Vec<NearOffsets>> {
        refuse("a realization that cannot read its near fields")
    }
    /// Each of `sites`' clocks by tick in `region` ([`Constitution::blank_clocks`]), a reading.
    fn read_blank_clocks(&mut self, _field: &Constitution, _region: &Region, _sites: &[usize]) -> Result<Vec<BlankClocks>> {
        refuse("a realization that cannot read its blanks' clocks")
    }
}

/// [measurement] **A realization's counters** ([`Realization::counters`]): its forward reads and returns, the site
/// pairs its contact met, the batches it split its reads into, and its largest batch's store in octets. A reading only.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RealizationCounters {
    pub reads: u64,
    pub returns: u64,
    pub pairs: u128,
    pub batches: u64,
    pub peak_store: u64,
}

/// The host's realization: the regions on the host's cores, each region's forward and reverse on
/// one core.
#[derive(Clone, Copy, Debug, Default)]
pub struct Host;

impl Realization for Host {
    fn read_and_return(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<i128>)> {
        field.read_and_return(regions)
    }
    fn switch_rows(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<crate::field::fovea::SwitchRow>> {
        field.switch_rows(regions)
    }
    fn read_faces(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<Vec<Option<TowerFace>>>> {
        field.read_faces(regions)
    }
    fn read_logits(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<ReadLogits>> {
        field.read_logits(regions)
    }
    fn read_landmarks(&mut self, field: &Constitution, region: &Region, question: usize, sites: &[usize], count: usize) -> Result<Vec<Vec<(usize, u64)>>> {
        field.landmarks(region, question, sites, count)
    }
    fn read_row_shares(&mut self, field: &Constitution, regions: &[Region], questions: &[usize]) -> Result<Vec<HeldRows>> {
        field.held_rows_all(regions, questions)
    }
    fn read_covector_shares(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<[u128; 2]>> {
        field.covector_shares(regions)
    }
    fn read_row_currents(&mut self, field: &Constitution, regions: &[Region], questions: &[usize], returning: bool) -> Result<Vec<Vec<RowCurrent>>> {
        regions.iter().zip(questions).map(|(r, &q)| field.row_currents(r, q, returning)).collect()
    }
    fn read_ticks(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<Vec<TickRead>>> {
        regions.par_iter().map(|r| field.tick_reads(r)).collect()
    }

    fn read_tick_charts(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i32>>>)> {
        let dw = field.declaration.width;
        let faces = field.read_faces(regions)?;
        let charts = regions
            .par_iter()
            .map(|r| {
                let stages = field.tick_charts(r)?;
                Ok(stages.iter().map(|s| (0..r.classes.len()).filter(|&t| r.unresolved[t]).flat_map(|t| s[t * dw..(t + 1) * dw].iter().copied()).collect()).collect())
            })
            .collect::<Result<Vec<Vec<Vec<i32>>>>>()?;
        Ok((faces, charts))
    }

    fn read_strand_tension(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<CrossingTension>> {
        regions
            .par_iter()
            .map(|r| {
                if !r.strand || r.targets.is_some() || r.stretches.is_some() || r.acts.is_some() {
                    return refuse("her tension is read on whole passages read by two streams");
                }
                let t = field.strand_tension(r.classes, r.past, r.second)?;
                Ok(CrossingTension { lambda: t.lambda, read: t.read, codes: t.codes, known_lambda: t.known_lambda, known_read: t.known_read, ..Default::default() })
            })
            .collect()
    }

    fn read_tick_scales(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i128>>>)> {
        let lanes = field.declaration.lanes;
        let faces = field.read_faces(regions)?;
        let scales = regions
            .par_iter()
            .map(|r| {
                let stages = field.tick_scales(r)?;
                Ok(stages.iter().map(|s| (0..r.classes.len()).filter(|&t| r.unresolved[t]).flat_map(|t| s[t * lanes..(t + 1) * lanes].iter().copied()).collect()).collect())
            })
            .collect::<Result<Vec<Vec<Vec<i128>>>>>()?;
        Ok((faces, scales))
    }

    fn read_near_offsets(&mut self, field: &Constitution, region: &Region, sites: &[usize]) -> Result<Vec<NearOffsets>> {
        field.near_offsets(region, sites)
    }

    fn read_blank_clocks(&mut self, field: &Constitution, region: &Region, sites: &[usize]) -> Result<Vec<BlankClocks>> {
        field.blank_clocks(region, sites)
    }
}

/// A held step read on regions it was not fit on
/// ([`Learner::read_step_on`]): its change to those regions' code (the stepped material's
/// code less the material's before the step, on `2^(−20)` bits), the further halvings of the last
/// size read ([`Learner::next_scale`]: the step stands at them unless refused), and whether
/// it refused the step. Read only under [`Learner::read_held`], `false` since November 3: a
/// declared comparison, never the law.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Next {
    pub change: i64,
    pub halvings: u32,
    pub refused: bool,
}

/// A section's receipt: its unresolved sites, its code before and after (on `2^(−20)` bits), its
/// halvings (`0` since the step fluxes, November 5, and still printed), whether a step was deposited,
/// and the held read of the step the section before deposited on this section's regions (only under
/// [`Learner::read_held`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Receipt {
    /// The sites the codes are of: each region's domain where it read an open site (§16.23).
    pub sites: usize,
    pub code_before: i64,
    /// The section's code reread under its step; none since the step fluxes (§16.47, Brandon, November 5 17:32).
    pub code_after: Option<i64>,
    pub halvings: u32,
    pub deposited: bool,
    pub next: Option<Next>,
    /// [measurement; §16.41] The step's first-order change of the section's code at its full size, `Σ_i g_i Δθ_i` on the
    /// codes' grain ([`predicted_change`]; `None` past its carrier), and the change a reread measured there (none since
    /// the step fluxes): the section's own parabola `e(μ) = aμ + bμ²` with `a` the first and `a + b` the second.
    pub predicted: Option<i64>,
    pub change: Option<i64>,
    /// [measurement] **The step before, priced on this section**: `Σ_i g_i Δθ_i` with `g`
    /// this section's covector at the material that stands and `Δθ` the step the section before stood at (its halvings
    /// released), on the codes' grain: the first-order change of this section's code were that step taken once more. Negative
    /// where the step before was short of what this section, which it was not fit on, would take; positive where it went
    /// past. `None` at a learner's first section, after a section that deposited nothing, or past its carrier.
    pub transfer: Option<i64>,
    /// [measurement] **The external price**, `p_ext =
    /// Σ_i g_i Δθᵉ_i` on the codes' grain, with `Δθᵉ` the step the moments would deposit before this section's covector
    /// moves them (`deposit_step(m_(s−1), v_(s−1))`): a step this section never shaped, priced on it as `transfer` prices the
    /// step before on the next section, with no self-alignment. `transfer − external` of the section before reads the
    /// step's curvature `ΔθᵀHΔθ` from the pass alone, with no reread. `None` past its carrier.
    pub external: Option<i64>,
    /// [measurement] **The predicted change by founded part** ([`predicted_parts`]):
    /// `predicted`'s terms gathered by part, [`PART_NAMES`] in order and the old entries last, each on the codes' grain; their sum
    /// stands within one unit a family and part under `predicted`. `None` past its carrier. A reading.
    pub predicted_parts: Option<[i64; PARTS + 1]>,
    /// [measurement] **The opening's code** by region, where the field has the opening's lift: the sum of
    /// `−log₂ p̂⁰_t(u_t)` over the region's compared places on `2^(−20)` bits, and their count (empty without the lift). Read at the material the
    /// section's comparison read, before its deposit.
    pub opening: Vec<(i64, usize)>,
    /// [measurement] **The comparison's own code by region**: the sum of `−log₂ p̂_t(u_t)`
    /// at the final face over the region's compared places on `2^(−20)` bits, and their count, in the regions' order, unweighed (the
    /// section's `code_before` weighs a region's sum by its weight where it carries one). Read at the material the section's comparison
    /// read, before its deposit. Why: a world's tension read at the opening's face holds 1.40 bits a place at the sentence world's answers
    /// where her final face codes them at 0.04, so a tension that is the news a reader can still absorb is read here.
    pub finals: Vec<(i64, usize)>,
    /// [measurement] **The comparison's own code by place**: `−log₂ p̂_t(u_t)` at the final face at each
    /// compared place on `2^(−20)` bits, a region's compared places in place order and the regions in theirs, so region `r`'s places are
    /// the `finals[r].1` after those of the regions before it and `finals[r].0` is their sum. Why: under two streams a world's region
    /// compares its expressions' places with its answers', and the expressions' draws are news no reader absorbs (99.8% of the arithmetic
    /// world's code at AB9w's section 400), so a world's tension is read at the places its law fixes, which only the world can name.
    pub final_places: Vec<i64>,
}
