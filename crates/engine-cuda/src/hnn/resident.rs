//! **The resident realization: a batch's state on the card and the schedule of its phases.** `Resident` implements the host's
//! `Realization` (`crates/engine/src/realization.rs`): the constitution uploaded whole, a section's regions packed into batches that fit
//! the card's measured memory, the forward's ticks and the reverse run over them, and the faces, logits and covectors fetched back. Its
//! own launches are the batch's base, the opening, the faces and the readings' gathers. THE_ENGINE §3 lists each kernel beside the
//! phase it serves, and the host is the reference these bits are read against (`athena parity`).

#[allow(unused_imports)]
use crate::hnn::field::*;
#[allow(unused_imports)]
use core::ffi::c_void;
#[allow(unused_imports)]
use std::time::Instant;
use rayon::prelude::*;

/// **One region's walk in a batch** on the host inside the card run: its first site in the
/// batch, its known stream's count, its open places, the landmarks, the acts, each place's operand and the scan (offers and what the return
/// keeps).
pub(crate) struct WalkRegion {
    pub(crate) base: usize,
    pub(crate) known: usize,
    pub(crate) places: usize,
    pub(crate) marks: holonics_engine::field::walkers::Landmarks,
    pub(crate) acts: Vec<(usize, usize, usize)>,
    pub(crate) operands: Vec<Vec<i32>>,
    pub(crate) scan: holonics_engine::field::walkers::Scan,
}

/// **The walkers' forward of a batch kept for its reverse** ([`WalkRegion`]): the class lists (each site's region's
/// distinct classes and the unit's mark, `lists[lo[t] .. lo[t] + n[t]]`, packed from `off[t]`) that the vote's return reads by, and the regions.
pub(crate) struct WalkKept<'c> {
    pub(crate) lists: Pooled<'c, u32>,
    pub(crate) lo: Pooled<'c, u32>,
    pub(crate) n: Pooled<'c, u32>,
    pub(crate) off: Pooled<'c, u64>,
    pub(crate) entries: usize,
    pub(crate) lo_host: Vec<u32>,
    pub(crate) n_host: Vec<u32>,
    pub(crate) off_host: Vec<u64>,
    pub(crate) lists_host: Vec<u32>,
    /// Her bare face at each open site's list, `(m << 62)/T` packed as the lists are: the face the walkers' symbols were weighed by.
    pub(crate) face: Vec<u64>,
    /// The walkers' mass `ρ` at each site on `2^(−16)` (the fovea's buffer, which the batch holds until its reverse).
    pub(crate) rho: u64,
    pub(crate) regions: Vec<WalkRegion>,
}
#[allow(unused_imports)]
use holonics_engine::field::{band_bits, landmarks_of, BlankClocks, CarryGates, Constitution, Declaration, ReadLogits, Realization, HeldRows, NearOffsets, RealizationCounters, RowCurrent, Region, Scale, TickRead, NEAR, SHARE_BITS, STATE_BITS};
#[allow(unused_imports)]
use holonics_engine::field::{level_cut, level_section, PACE_BITS};
#[allow(unused_imports)]
use holonics_engine::field::{TowerError, TowerFace, MATERIAL_BITS, UNCOMPARED};
#[allow(unused_imports)]
use crate::cuda::{Dim3, Module};
#[allow(unused_imports)]
use crate::hnn::card::{Card, CardBuffer, CardError};

pub(crate) const IMAGE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/field.ptx"));

pub(crate) const THREADS: u32 = 256;
/// [realization] The sites a thread of the open places' per-entry sums walks (the kernels' `BLANK_TILE`).
pub(crate) const BLANK_TILE: u64 = 512;
/// [realization] The blocks of `field_spread` (a region a block) and `field_sums` (a head and a region a block), the kernels'
/// `SPREAD_THREADS` and `SUMS_THREADS`.
pub(crate) const SPREAD_THREADS: u32 = 672;
pub(crate) const SUMS_THREADS: u32 = 1024;
/// [realization] The block of `field_blank_live_scan`, one block a batch (the kernel's `BLANK_SCAN_THREADS`).
pub(crate) const BLANK_SCAN_THREADS: u32 = 1024;
/// [realization] The block of `field_paces`, whose clocks are block scans (the kernel's `PACE_SCAN_THREADS`).
pub(crate) const PACE_SCAN_THREADS: u32 = 256;
/// [realization] The block of `field_blank_dz`, one block a site (the kernel's `BLANK_DZ_THREADS`).
pub(crate) const BLANK_DZ_THREADS: u32 = 256;

/// The device octets the runs keep to (the board's, the desktop included): 14.5 GiB of the 4080 SUPER's 16, about 1.5 GiB left to the
/// desktop (Brandon, November 19 19:24 UTC; 12 GiB before, under which a section of the store line was cut into three batches).
pub(crate) const BOARD_CEILING: u64 = 29 << 29;

/// Octets kept free beside a batch's counted allocations for the driver, the material and the
/// allocator's grain.
pub(crate) const MARGIN: u64 = 1 << 30;

pub(crate) type Result<T> = std::result::Result<T, TowerError>;

pub(crate) fn device(error: CardError) -> TowerError {
    TowerError::Realization(format!("the card: {error}"))
}

/// The batch's words (`FieldWords` in `kernels/field.cu`, field for field).
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(crate) struct Words {
    pub(crate) d: u32,
    pub(crate) h: u32,
    pub(crate) n: u32,
    pub(crate) still: u32,
    pub(crate) f: u32,
    pub(crate) a: u32,
    pub(crate) frames: u32,
    pub(crate) lanes: u32,
    pub(crate) beta: i32,
    pub(crate) ctrits: u32,
    pub(crate) nclasses: u32,
    pub(crate) dsbits: u32,
    pub(crate) m: u32,
    pub(crate) m2: u32,
    pub(crate) span: u32,
    pub(crate) digits: u32,
    pub(crate) t: u32,
    pub(crate) r: u32,
    pub(crate) slots: u32,
    pub(crate) band: u32,
    pub(crate) pairs: u64,
    pub(crate) ln2_lo: u64,
    pub(crate) ln2_hi: u64,
    pub(crate) theta: u64,
    pub(crate) enc: u64,
    pub(crate) enc_before: u64,
    pub(crate) enc_after: u64,
    pub(crate) q: u64,
    pub(crate) q_bias: u64,
    pub(crate) v: u64,
    pub(crate) v_bias: u64,
    pub(crate) out: u64,
    pub(crate) out_bias: u64,
    pub(crate) wa: u64,
    pub(crate) a_bias: u64,
    pub(crate) wb: u64,
    pub(crate) b_bias: u64,
    pub(crate) w: u64,
    pub(crate) w_bias: u64,
    pub(crate) read: u64,
    pub(crate) read_bias: u64,
    pub(crate) rq: u64,
    pub(crate) rv: u64,
    pub(crate) rout: u64,
    pub(crate) ra: u64,
    pub(crate) rb: u64,
    pub(crate) rw: u64,
    pub(crate) rread: u64,
    pub(crate) phasor: u64,
    pub(crate) ring_off: u64,
    pub(crate) ring_n: u64,
    pub(crate) decay: u64,
    pub(crate) dreach: u64,
    pub(crate) roots: u64,
    pub(crate) site_region: u64,
    pub(crate) site_pos: u64,
    pub(crate) region_off: u64,
    pub(crate) region_eoff: u64,
    pub(crate) classes: u64,
    pub(crate) unresolved: u64,
    pub(crate) definite: u64,
    // [E] Each site's row computed where its region's room is cut to its windows (`Region::window`); none where no region of
    // the batch is cut.
    pub(crate) computed: u64,
    // Each site whose blank face a clock reads: silent, and at or before its region's silent stretch's first place (every
    // silent site under the per-blank clock). The blank clock's face kernels read these sites alone.
    pub(crate) blank_read: u64,
    pub(crate) mix_off: u64,
    pub(crate) mix_class: u64,
    pub(crate) mix_share: u64,
    pub(crate) status: u64,
    pub(crate) met: u64,
    pub(crate) x: u64,
    pub(crate) qkv: u64,
    pub(crate) qf: u64,
    pub(crate) vf: u64,
    pub(crate) cls: u64,
    pub(crate) class_off: u64,
    pub(crate) members: u64,
    pub(crate) pn: u64,
    pub(crate) pcls: u64,
    pub(crate) poff: u64,
    pub(crate) pmem: u64,
    pub(crate) e: u64,
    pub(crate) e_prev: u64,
    pub(crate) y: u64,
    pub(crate) pa: u64,
    pub(crate) pb: u64,
    pub(crate) pc: u64,
    pub(crate) bits: u64,
    pub(crate) face: u64,
    pub(crate) amin: u64,
    pub(crate) sw: u64,
    pub(crate) sv: u64,
    pub(crate) sc: u64,
    pub(crate) ce: u64,
    pub(crate) cv: u64,
    pub(crate) cw: u64,
    pub(crate) moment: u64,
    pub(crate) echo_has: u64,
    pub(crate) echo_b: u64,
    pub(crate) echo_logits: u64,
    pub(crate) trips: u64,
    pub(crate) qf32: u64,
    pub(crate) decay_t: u64,
    pub(crate) dpb: u64,
    pub(crate) dlist: u64,
    pub(crate) dstart: u64,
    pub(crate) olist: u64,
    pub(crate) ostart: u64,
    pub(crate) temper_at: u64,
    /// Each head's friction of distance (`theta[friction_at + 2 h + kind]` on `2^(−16)` bits an octave,
    /// [`holonics_engine::field::Declaration::friction`]); `u64::MAX` where the field has none.
    pub(crate) friction_at: u64,
    /// The friction's gate (`theta[gate_at + h D + i]`, `a_h` on `2^(−24)`,
    /// [`holonics_engine::field::Declaration::friction_gate`]; `u64::MAX` where none), its largest word, and the tick's gate `[t][H]` on
    /// `2^(−16)` bits an octave and its covector `[t][H]` on `2^(−24)` (zero pointers where none).
    pub(crate) gate_at: u64,
    pub(crate) rgate: u64,
    pub(crate) fgate: u64,
    pub(crate) dfgate: u64,
    pub(crate) fine_roots: u64,
    pub(crate) gcov: u64,
    pub(crate) sb: u64,
    pub(crate) pr: u64,
    pub(crate) pq: u64,
    pub(crate) pq32: u64,
    pub(crate) pscale: u64,
    pub(crate) dp: u64,
    pub(crate) probe: u64,
    pub(crate) probe_bias: u64,
    pub(crate) rprobe: u64,
    // The turned heads' own clocks (§16, `FieldWords`' tail, field for field).
    pub(crate) paced: u32,
    pub(crate) pace_at: u64,
    pub(crate) pi_lo: u64,
    pub(crate) pi_hi: u64,
    pub(crate) kappa: u64,
    pub(crate) tau: u64,
    pub(crate) sigma: u64,
    pub(crate) plain: u64,
    pub(crate) pframe: u64,
    pub(crate) gtau: u64,
    pub(crate) gsig: u64,
    pub(crate) cds: u64,
    pub(crate) dsshare: u64,
    // [§16.44] A tick's blanks' rates, and the face they were read from (zero where the tick reads the pass's clocks).
    pub(crate) blank_rate: u64,
    pub(crate) blank_masses: u64,
    pub(crate) blank_totals: u64,
    // [measurement] Every silent place runs its own rate past the last arrival too (the host's `Constitution::per_blank_clock`).
    pub(crate) per_blank: u64,
    // The depth rings' count (`Declaration::depth`).
    pub(crate) depth: u64,
    // Past the last arrival a silent place runs at the bare rate (the host's
    // `Constitution::bare_stretch`).
    pub(crate) bare_stretch: u64,
    // [definition] The carry circles (`Declaration::carry`): their count `C`, their charts' and
    // biases' offsets in the material (`Loci::carry`, `carry_bias`) and the charts' reach, and (set per tick) the charts' reads `q`, `ℓ` `[t][2C]`,
    // the gate `γ` `[t][2C]`, the scan's operand `[t][2C]` and the drive coupled through the leak `[t][2C]`.
    pub(crate) carry: u64,
    pub(crate) wg: u64,
    pub(crate) wgb: u64,
    pub(crate) rg: u64,
    pub(crate) pg: u64,
    pub(crate) pgam: u64,
    pub(crate) pqm: u64,
    pub(crate) pkb: u64,
    // The skin's site addresses `[p][l][t]` three words each (`FieldWords::saddr`), the clock's own beside `sigma`.
    pub(crate) saddr: u64,
    // [definition] The triads
    // (`Declaration::triads`): their count `J`, the chart's and its biases' offsets in the material (`Loci::triad`, `triad_bias`) and the
    // chart's reach, the return's offset (`Loci::w_triad`) and reach, and (set per tick) the chart's read `abg` `[t][6J]` and the products `p`
    // and `c^T` `[t][2J]`. Zero where `J = 0`, where no kernel reads them.
    pub(crate) triads: u64,
    pub(crate) wt: u64,
    pub(crate) wtb: u64,
    pub(crate) rt: u64,
    pub(crate) wtr: u64,
    pub(crate) rwt: u64,
    pub(crate) pabg: u64,
    pub(crate) ptp: u64,
    pub(crate) pct: u64,
    // Whether the triads' legs stand at the site (`Declaration::crossing`): one where they do, zero where they are the
    // strand's.
    pub(crate) crossing: u64,
    // The clock's skins (`FieldWords::skin`, `cskin`): a paced head's skin of each support pair `[p][pair][l]` and
    // of each crowd edge `[p][t][slot][l]`, 32 bits each, formed once a clock by `field_skin_fill`. Zero where the batch keeps none.
    pub(crate) skin: u64,
    pub(crate) cskin: u64,
    // The skins' support stride: each region's prefix of `S_r K_r` (`FieldWords::region_soff`) and their sum `E2`.
    pub(crate) region_soff: u64,
    pub(crate) skin_entries: u64,
    // A clock's near phases and skins (`FieldWords::mphase`, `mskin`), the moment modes' map and their count.
    pub(crate) mphase: u64,
    pub(crate) mskin: u64,
    pub(crate) mcmap: u64,
    pub(crate) tm: u64,
    // [definition] The field that reads twice (`FieldWords::mark_at`, `mark_share`): the strengths'
    // offset in the material, and on the second read each silent site's shares of the face the first read gave it `[t][A]` (zero elsewhere and on a
    // first read).
    pub(crate) mark_at: u64,
    pub(crate) mark_share: u64,
    // [measurement] The known stream (`FieldWords::before`): one where every site of the batch
    // hears only what stands before it (the host's ruler at `3`, `Constitution::ruler_far`), zero under the law.
    pub(crate) before: u64,
    // A passage read by two streams (`FieldWords::site_place`, `region_heard`): each site's place and each region's
    // count of sites that can be heard, zero (null) where the batch holds no strand.
    pub(crate) site_place: u64,
    pub(crate) region_heard: u64,
    // The pumped circles (`FieldWords::pump`): one where the circles are pumped (`Declaration::pump`), the pump
    // chart's and its bias's offsets in the material (`Loci::pump`, `pump_bias`) and its reach, and (set per tick) the chart's read `p` `[t][2C]` and
    // the pump `η` `[t][2C]`. Zero where the circles are not pumped.
    pub(crate) pump: u64,
    pub(crate) wp: u64,
    pub(crate) wpb: u64,
    pub(crate) rp: u64,
    pub(crate) pp: u64,
    pub(crate) peta: u64,
    // Each turned ring's skin denominator and rate of fade (`FieldWords::skin_k`, `skin_b`: the host's
    // `Constitution::skin_denominator_of` and `skin_rate`), and the covector's fades where the rings hold them (`FieldWords::gfade`, zero
    // where they do not).
    pub(crate) skin_k: u64,
    pub(crate) skin_b: u64,
    pub(crate) gfade: u64,
    // Where the classes fade at their own rates, the material's offset of the paced heads' fade rows
    // (`FieldWords::fade_rate_at`, the host's `Loci::fade_rate`); `u64::MAX` where they do not.
    pub(crate) fade_rate_at: u64,
    // Each site's stretch start in a passage read as its stretches (`FieldWords::site_stretch`); zero (null) where the
    // batch holds none.
    pub(crate) site_stretch: u64,
}

pub(crate) fn arg<T>(v: &mut T) -> *mut c_void {
    (v as *mut T).cast()
}

/// One tick's carriers on the card.
/// A field's uploaded run buffers ([`Resident::upload`]), held while its words are read.
pub(crate) struct Upload<'c> {
    pub(crate) _pack: Pooled<'c, u8>,
    pub(crate) _face: Option<Pooled<'c, u64>>,
    pub(crate) met: Pooled<'c, u64>,
}

/// A batch's staged tables ([`Resident::stage`]).
pub(crate) struct Staged<'c> {
    pub(crate) site_pos: Vec<u32>,
    pub(crate) region_off: Vec<u32>,
    pub(crate) classes: Vec<u32>,
    pub(crate) unresolved: Vec<u8>,
    pub(crate) definite: Vec<u8>,
    pub(crate) echo_has: Vec<u8>,
    pub(crate) mix_off: Vec<u32>,
    pub(crate) mix_class: Vec<u32>,
    pub(crate) mix_share: Vec<u32>,
    pub(crate) site_weight: Vec<(u64, u64)>,
    pub(crate) pairs: usize,
    /// The skins' support entries `E2 = Σ_r S_r K_r`.
    pub(crate) skin_entries: usize,
    pub(crate) sites: usize,
    pub(crate) _tables: Pooled<'c, u8>,
    pub(crate) status: Pooled<'c, u32>,
    /// Read through `words.x`; held here for its memory.
    pub(crate) _x: Pooled<'c, i64>,
}

/// [realization] **What a batch's reads stand on** ([`Resident::batch_base`]): everything a
/// read does before its opening `x⁰`, none of which the opening's state reaches. The host's `Constitution::pass_with` reads the region's clocks
/// (`paces`) and moments (`moments_of`) from the region and the constitution alone, the opening's comparison from the cavity openings, which open
/// no site on a mark (`cavity_forward` passes none), and the level's news from that comparison (`level_news`); only `open` takes the marks. So a
/// field that reads twice ([`Declaration::mark`]) stages its regions, forms the base clock and its moments, reads the opening's comparison,
/// fetches the news and cuts its level once a batch, and both reads stand on them: the first read's opening is the built one, the second's carries
/// the marks, and from the opening on each read is its own. The opening's comparison is kept here until the first read that returns returns
/// through it. [G180] Where the field reads twice both reads are compared, and the opening's comparison returns the same bits in each (it reads
/// the base clock and the cavity openings, no read's state): the first read takes it twice into the covector and leaves the base clock's
/// covectors it gave (`early`) for the second read's reverse. The clock's stores (the skins, the near phases) are each clock's: a read after
/// the first forms the base clock's again before its first tick (`reads`).
pub(crate) struct BatchBase<'c> {
    pub(crate) st: Staged<'c>,
    /// The base clock (§16): its rates, clocks, variations, skin addresses, plainness and frames, and the site moments on it (§15.1).
    pub(crate) kappa: Pooled<'c, i64>,
    pub(crate) tau: Pooled<'c, i64>,
    pub(crate) sigma: Pooled<'c, i64>,
    pub(crate) saddr: Pooled<'c, i64>,
    pub(crate) plain: Pooled<'c, u8>,
    pub(crate) pframe: Pooled<'c, i64>,
    pub(crate) moment: Pooled<'c, i64>,
    /// The clock's skins and its near phases and skins, one store each for the batch, formed again at each clock.
    pub(crate) _skins: Option<(Pooled<'c, u32>, Pooled<'c, u32>)>,
    pub(crate) _clock_store: Option<(Pooled<'c, u32>, Pooled<'c, u32>)>,
    /// The base clock's second skin addresses, near skins, crowd skins and moments ([`SecondFade`]).
    pub(crate) _second: Option<(Pooled<'c, i64>, Pooled<'c, u32>, Pooled<'c, u32>, Pooled<'c, i64>)>,
    pub(crate) opening: Option<Opening<'c>>,
    /// [G180] The base clock's covectors the opening's comparison gave (`τ`, `σ`), left by the first read for the second's reverse.
    pub(crate) early: Option<(Pooled<'c, i128>, Pooled<'c, i128>)>,
    pub(crate) tb: Option<TowerBatch<'c>>,
    /// The reads taken on this base so far.
    pub(crate) reads: usize,
}

/// **The cavity's kept forward of a strand batch** ([`Resident::strand_cavity`]): the standing moments' kept operands
/// (none on a field with no moment mode), the cavity moments `[t][2M]` the open places read and their two sides.
pub(crate) struct StrandBase<'c> {
    pub(crate) keep: Option<MomentKeep<'c>>,
    pub(crate) cmoment: Pooled<'c, i64>,
    pub(crate) sb: Pooled<'c, i64>,
    pub(crate) sa: Pooled<'c, i64>,
    /// The same at the rings' second fades ([`SecondFade`]), where they hold them.
    pub(crate) second: Option<Box<StrandBase<'c>>>,
}

/// **The rings' second fades on the card** (the host's `Declaration::twin`): the run's second decays, skin
/// denominators and rates of fade (uploaded with the material), the covector's second fades (set where the run returns), and the base clock's
/// second skin addresses, near skins, crowd skins and moments (taken by the batch's base). The second fades' moments are the first's kernels
/// on words whose skins are these ([`Resident::second_words`]): the same clock, phases, strands and encodings, at the second skins.
#[derive(Clone, Copy, Default)]
pub(crate) struct SecondFade {
    pub(crate) decay: u64,
    pub(crate) skin_k: u64,
    pub(crate) skin_b: u64,
    pub(crate) gfade: u64,
    pub(crate) saddr: u64,
    pub(crate) mskin: u64,
    pub(crate) cskin: u64,
    pub(crate) moment: u64,
}

impl BatchBase<'_> {
    /// The words of the base clock, in [`set_clock`]'s order.
    pub(crate) fn clock(&self) -> [u64; 7] {
        [self.kappa.device_ptr(), self.tau.device_ptr(), self.sigma.device_ptr(), self.plain.device_ptr(), self.pframe.device_ptr(), self.moment.device_ptr(), self.saddr.device_ptr()]
    }
}

/// What a profiled call's time is charged to.
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Copy,
    Alloc,
}

/// [definition] **The card's buffers are kept and reused, not freed with each
/// batch** (measured November 1, 153 calls of a lap's opening: a batch's ~60 allocations and frees took 42 %
/// of the card's wall time, `cuMemAlloc` and `cuMemFree` each tens of microseconds and a free draining the
/// stream). A buffer a batch is done with returns to its size class; the next batch takes one of its class
/// (a class is a multiple of an eighth of the power of two above, so a buffer is at most a quarter too long).
/// What the kept buffers cannot supply (a class up to twice the request's) is allocated; when the live buffers, the kept
/// ones and the new one pass the batch budget, a plain take is first served by the least kept buffer of its type at least
/// its class (P58 item 1, at [`Resident::take`]), and otherwise the largest kept ones are freed first, one at a time. The contents of a taken buffer are undefined, zeroed where
/// the call says so; the work of the stream is ordered, so a buffer a queued kernel still reads is never
/// overwritten before it has.
///
/// [realization] **Once a request is a visible share of the budget, the buffers are ranges of one
/// block** ([`Block`], [`Ranges`]): one allocation carved by address, a taken buffer the lowest free range that holds its length (a
/// small one the highest), a returned one joined to the free ranges it touches. A range has the length asked, in whole memset words,
/// and no class, and the driver is called for it neither at the take nor at the return. What the block cannot hold spills to the
/// kept buffers above, whose budget is then what the block left. Reason (the lead's profile of 20 sections of the store line,
/// November 29): a section is cut into 6.35 batches that each fill the budget, a batch's buffers are sized by that batch, and the
/// live set's peak (14.8 GB at the classes' lengths) passed the budget (13.6 GB), so nothing stayed kept from one batch to the next:
/// 194 allocations and 151 frees a section, 12.9 GB allocated a section, 0.21 s of the driver's time, and each free drains the
/// stream ([`CardBuffer`]'s drop). The classes exist to match a kept buffer to a later request; a range needs no match.
pub(crate) trait Poolable: Copy + Sized + 'static {
    fn list<'a, 'c>(pools: &'a mut Pools<'c>) -> &'a mut Vec<(usize, CardBuffer<'c, Self>)>;
}

#[derive(Default)]
pub(crate) struct Pools<'c> {
    pub(crate) u8s: Vec<(usize, CardBuffer<'c, u8>)>,
    pub(crate) u32s: Vec<(usize, CardBuffer<'c, u32>)>,
    pub(crate) i32s: Vec<(usize, CardBuffer<'c, i32>)>,
    pub(crate) u64s: Vec<(usize, CardBuffer<'c, u64>)>,
    pub(crate) i64s: Vec<(usize, CardBuffer<'c, i64>)>,
    pub(crate) i128s: Vec<(usize, CardBuffer<'c, i128>)>,
    /// The octets of the buffers taken and not yet returned, and of those kept.
    pub(crate) live: u64,
    pub(crate) retained: u64,
    /// The card's block once a request has opened it, the live octets that are its ranges, and whether the driver refused it.
    pub(crate) block: Option<Block<'c>>,
    pub(crate) in_block: u64,
    pub(crate) block_refused: bool,
    /// [measurement; G143] The live octets by the line of the take that holds them.
    pub(crate) live_by_line: std::collections::BTreeMap<u32, u64>,
}

macro_rules! poolable {
    ($t:ty, $f:ident) => {
        impl Poolable for $t {
            fn list<'a, 'c>(pools: &'a mut Pools<'c>) -> &'a mut Vec<(usize, CardBuffer<'c, Self>)> {
                &mut pools.$f
            }
        }
    };
}
poolable!(u8, u8s);
poolable!(u32, u32s);
poolable!(i32, i32s);
poolable!(u64, u64s);
poolable!(i64, i64s);
poolable!(i128, i128s);
impl Pools<'_> {
    /// Free the kept buffer of the most octets, of any element type.
    pub(crate) fn free_largest(&mut self) -> u64 {
        fn largest<T>(list: &[(usize, CardBuffer<'_, T>)]) -> Option<(usize, u64)> {
            list.iter().enumerate().map(|(i, (c, _))| (i, (*c * core::mem::size_of::<T>()) as u64)).max_by_key(|&(_, o)| o)
        }
        let candidates = [largest(&self.u8s), largest(&self.u32s), largest(&self.i32s), largest(&self.u64s), largest(&self.i64s), largest(&self.i128s)];
        let Some((which, (i, octets))) = candidates.iter().enumerate().filter_map(|(w, c)| c.map(|c| (w, c))).max_by_key(|&(_, (_, o))| o) else {
            self.retained = 0;
            return 0;
        };
        match which {
            0 => drop(self.u8s.swap_remove(i)),
            1 => drop(self.u32s.swap_remove(i)),
            2 => drop(self.i32s.swap_remove(i)),
            3 => drop(self.u64s.swap_remove(i)),
            4 => drop(self.i64s.swap_remove(i)),
            _ => drop(self.i128s.swap_remove(i)),
        }
        self.retained = self.retained.saturating_sub(octets);
        octets
    }

}

/// The elements of the size class holding `len`: a multiple of an eighth of the power of two above it
/// (and of four, the memset's word).
pub(crate) fn size_class(len: usize) -> usize {
    let len = len.max(4);
    let top = len.next_power_of_two();
    let step = (top / 8).max(4);
    len.div_ceil(step) * step
}

/// [realization] The grain of a range of the block, its start's and its length's, in octets: the driver's own allocations
/// start on it, and every element type's alignment divides it.
pub(crate) const BLOCK_GRAIN: u64 = 256;
/// [realization] A request under one part in this many of the block is small: it does not open the block,
/// and it is carved from the block's high end, so a small buffer that outlives its batch (a slot table, an upload) stands apart from
/// the low end, where a batch's large stores are laid and returned together.
pub(crate) const BLOCK_SMALL: u64 = 1024;

/// The free ranges of a block of octets, by address.
#[derive(Default)]
pub(crate) struct Ranges {
    /// Each free range's length by its start; no two touch (a returned range joins its neighbours).
    free: std::collections::BTreeMap<u64, u64>,
    size: u64,
}

impl Ranges {
    /// A block of `size` octets (whole grains), all free.
    pub(crate) fn new(size: u64) -> Self {
        let size = size / BLOCK_GRAIN * BLOCK_GRAIN;
        Self { free: (size > 0).then_some((0, size)).into_iter().collect(), size }
    }

    pub(crate) fn size(&self) -> u64 {
        self.size
    }

    /// The octets a request of `octets` holds: whole grains, one at least.
    pub(crate) fn grains(octets: u64) -> u64 {
        octets.max(1).div_ceil(BLOCK_GRAIN) * BLOCK_GRAIN
    }

    /// The start of a range holding `octets`: the low end of the lowest free range that holds them, or, `high`, the high end of
    /// the highest. None where no free range holds them, and nothing moves.
    pub(crate) fn take(&mut self, octets: u64, high: bool) -> Option<u64> {
        let need = Self::grains(octets);
        let (start, len) = if high { self.free.iter().rev().find(|(_, len)| **len >= need) } else { self.free.iter().find(|(_, len)| **len >= need) }.map(|(s, l)| (*s, *l))?;
        self.free.remove(&start);
        if len > need {
            self.free.insert(if high { start } else { start + need }, len - need);
        }
        Some(if high { start + len - need } else { start })
    }

    /// Return the range [`take`](Self::take) gave at `start` for `octets`; it joins the free ranges it touches.
    pub(crate) fn give(&mut self, start: u64, octets: u64) {
        let need = Self::grains(octets);
        let (mut at, mut len) = (start, need);
        if let Some((&before, &before_len)) = self.free.range(..start).next_back() {
            debug_assert!(before + before_len <= start, "a range returned twice");
            if before + before_len == start {
                self.free.remove(&before);
                (at, len) = (before, len + before_len);
            }
        }
        if let Some(after_len) = self.free.remove(&(start + need)) {
            len += after_len;
        }
        debug_assert!(self.free.range(at..at + len).next().is_none(), "a range returned over a free one");
        self.free.insert(at, len);
    }

    /// The free octets and the longest free range.
    pub(crate) fn room(&self) -> (u64, u64) {
        (self.free.values().sum(), self.free.values().copied().max().unwrap_or(0))
    }
}

/// The card's block: one allocation, the octet of its first whole grain, and its free ranges from there.
pub(crate) struct Block<'c> {
    pub(crate) octets: CardBuffer<'c, u8>,
    pub(crate) base: u64,
    pub(crate) ranges: Ranges,
}

/// Host arrays packed into one buffer for one transfer, each at a 16-octet boundary (a transfer of its own
/// costs tens of microseconds and drains the stream; a batch's fourteen were a tenth of its host time).
#[derive(Default)]
pub(crate) struct Packed {
    pub(crate) bytes: Vec<u8>,
}

impl Packed {
    /// The octet offset of `values`, appended (plain integers only).
    pub(crate) fn put<T: Copy>(&mut self, values: &[T]) -> u64 {
        while self.bytes.len() % 16 != 0 {
            self.bytes.push(0);
        }
        let at = self.bytes.len();
        // SAFETY: the arrays packed are slices of integers, read as the octets that hold them.
        self.bytes.extend_from_slice(unsafe { std::slice::from_raw_parts(values.as_ptr().cast::<u8>(), core::mem::size_of_val(values)) });
        at as u64
    }
}

/// A buffer taken from the card's pool; it returns there when dropped. It stands for a `CardBuffer`
/// (dereferences to it) whose length is at least what was asked: the length asked in whole memset words where it is a range of
/// the block, its class where the driver gave it.
pub(crate) struct Pooled<'c, T: Poolable> {
    /// Its elements and its buffer, held where no drop runs: a range of the block is a span the block owns the octets of
    /// ([`Card::span`]), and a buffer of the driver's is taken out again when it returns to its list.
    pub(crate) buf: Option<(usize, core::mem::ManuallyDrop<CardBuffer<'c, T>>)>,
    /// The start of its range, where it is a range of the block.
    pub(crate) range: Option<u64>,
    pub(crate) pools: std::rc::Rc<std::cell::RefCell<Pools<'c>>>,
    /// [measurement; G143] The line of the take that holds it (the live set by take site, a reading).
    pub(crate) line: u32,
}

impl<'c, T: Poolable> std::ops::Deref for Pooled<'c, T> {
    type Target = CardBuffer<'c, T>;
    fn deref(&self) -> &Self::Target {
        &self.buf.as_ref().expect("a pooled buffer holds its card buffer until it is dropped").1
    }
}

impl<T: Poolable> Drop for Pooled<'_, T> {
    fn drop(&mut self) {
        if let Some((cap, buf)) = self.buf.take() {
            let octets = (cap * core::mem::size_of::<T>()) as u64;
            let mut pools = self.pools.borrow_mut();
            // (a range holds whole grains, and its span is never dropped: the octets are the block's)
            let held = if self.range.is_some() { Ranges::grains(octets) } else { octets };
            pools.live = pools.live.saturating_sub(held);
            if let Some(v) = pools.live_by_line.get_mut(&self.line) {
                *v = v.saturating_sub(held);
            }
            match self.range {
                Some(start) => {
                    pools.in_block = pools.in_block.saturating_sub(held);
                    pools.block.as_mut().expect("a range outlives no block: each holds the pools its block stands in").ranges.give(start, octets);
                }
                None => {
                    pools.retained += octets;
                    T::list(&mut pools).push((cap, core::mem::ManuallyDrop::into_inner(buf)));
                }
            }
        }
    }
}

/// **The field on the card**: its image, the card it runs on and the octets a batch may take.
/// [realization] The largest magnitude two signed digits of eight bits hold as `tc_digits` cuts a word
/// (`d₀ + 2⁸ d₁`, each `d ∈ [−128, 127]`): a weight within it takes two planes.
const TC_TWO: u32 = 127 + 256 * 127;
/// The uploads whose units are kept: a section's fine field and its level's, with room for a reading's own.
const UNIT_TABLES: usize = 4;

/// The chart's facets on the card for one strand's batch ([`Resident::facet`]): the symbols' chart and the columns,
/// the chart's circles `B` and width `J`, the tick whose charges the chart reads, the chart's read covector a place once the reverse has
/// formed it (zero before), and the drive's return's two sums (`[B][2][J]` and `[A][J]`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct FacetCard {
    pub(crate) chi: u64,
    pub(crate) w: u64,
    /// The balance's periods (`[B]`) and columns, zero where the chart reads none.
    pub(crate) periods: u64,
    pub(crate) cb: u64,
    pub(crate) b: u32,
    pub(crate) j: u32,
    pub(crate) last: usize,
    pub(crate) g: u64,
    pub(crate) dw: u64,
    pub(crate) dchi: u64,
}

pub struct Resident<'c> {
    pub(crate) card: &'c Card,
    pub(crate) module: Module,
    pub(crate) budget: u64,
    pub(crate) times: FieldTimes,
    pub(crate) profile: Option<std::cell::RefCell<FieldProfile>>,
    /// The head a launch is made for, where the launches go a head at a time (a profile's reading by head).
    pub(crate) head: std::cell::Cell<Option<u32>>,
    /// [measurement] The tick a launch is made for: `k` in the forward, `RETURN_TICK + k` in the return (a profile's
    /// reading by tick).
    pub(crate) tick: std::cell::Cell<Option<u32>>,
    /// [measurement; P61 item 3] The last launch's timed ns, under the profile.
    pub(crate) last_ns: std::cell::Cell<u128>,
    /// [realization; P61 item 4f] The outer passes' slots for their largest words and the next slot ([`Resident::outer_slot`]).
    pub(crate) outer_maxima: std::cell::RefCell<Option<(Pooled<'c, u64>, usize)>>,
    /// [realization] **Each family's unit as the card reads it**, keyed by the material's address on the card and the
    /// family's first entry: the places every entry of the family holds under its read part (the common trailing zeros of its words) and the
    /// digit planes of eight bits its words take once read in that unit (two where every `|θ ≫ s|` stands within `TC_TWO`, else four). Read
    /// from the material as each upload writes it ([`Resident::upload`]); a family on its lattice ([`holonics_engine::field::Lattice`]) is read
    /// as its count, the same integers.
    pub(crate) units: std::cell::RefCell<std::collections::VecDeque<(u64, std::collections::HashMap<u64, (u32, u32)>)>>,
    /// The test build's negative control: the clock's fill withheld, its store left at `SKIN_UNFILLED`.
    #[cfg(test)]
    pub(crate) unfilled: std::cell::Cell<bool>,
    /// [measurement] The ruler build's histograms of the words' bits (`BITS_NAMES` by clock by bit length).
    #[cfg(feature = "ruler-bits")]
    pub(crate) bits: std::cell::RefCell<Option<CardBuffer<'c, u64>>>,
    pub(crate) pools: std::rc::Rc<std::cell::RefCell<Pools<'c>>>,
    /// A held read's rows by where their mass lies (a reading for the receipts): the regions' answer starts
    /// while it is read, and the cells `[tick · heads + head][rows, question, soft_near, other, current, question_far, far_effective, far_rows]` summed.
    pub(crate) held_questions: std::cell::RefCell<Option<Vec<usize>>>,
    /// [measurement, §16.20] While a covector's shares are read, `[h][near, far]` summed over the batches.
    pub(crate) covector_shares: std::cell::RefCell<Option<Vec<i128>>>,
    /// The heard rows' gate covector of the batch just returned (`a` then `b`), added into the material's covector
    /// past the card's once the batch's covector is fetched.
    pub(crate) heard_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// The chart's columns' covector past the card's material, summed over a run's batches.
    pub(crate) chart_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// Where a strand's batch holds the chart: its facets' operands on the card while the batch's ticks run (the
    /// drive into the circles, its return, and the charges' covector at the last tick).
    pub(crate) facet: std::cell::RefCell<Option<FacetCard>>,
    /// The fovea's map's covector past the card's material, summed over a run's batches.
    pub(crate) fovea_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// The runs begun at an edge's weights by class (`[t][A]`) from the batch's forward, kept
    /// for its reverse (none where the units do not stand).
    pub(crate) fovea_run: std::cell::RefCell<Option<Pooled<'c, i128>>>,
    /// The keys' weights by class (`[t][A]`) from the batch's forward, kept for its reverse
    /// (none where the keys do not stand).
    pub(crate) fovea_key: std::cell::RefCell<Option<Pooled<'c, i128>>>,
    /// The slips' weights by class (`[t][A]`) from the batch's forward, kept for its reverse
    /// (none where no slip stands).
    pub(crate) fovea_slip: std::cell::RefCell<Option<Pooled<'c, i128>>>,
    /// The runs begun at a figure's weights by class, and the first grade's kind, where the
    /// figures stand ([`holonics_engine::field::fovea::FoveaRows::figured`]).
    pub(crate) fovea_fig: std::cell::RefCell<Option<(Pooled<'c, i128>, u32)>>,
    /// The walkers' forward of a batch, kept for its reverse: the class lists the gather and
    /// the vote's return read, and each region's scan with what its return reads (none where no walker stands).
    pub(crate) walk_kept: std::cell::RefCell<Option<WalkKept<'c>>>,
    /// The walkers' rows' covector over a run's batches, in their material's order.
    pub(crate) walk_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// The ring's rows' covector over a run's batches, in their material's order (the host's
    /// `RingRows::returned`, its scan beside the card).
    pub(crate) ring_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// What the ring wrote into the batch's medium, region by region (the
    /// region, its first site, its count of places, its classes and the scan), for the return; none where the ring joins her face.
    pub(crate) ring_written: std::cell::RefCell<Option<Vec<(usize, usize, usize, Vec<usize>, holonics_engine::field::ring::Written)>>>,
    /// [arm A] The medium's covector at the batch's sites (`D` a site, `2^(−24)`), fetched where the reverse ends, for the ring's return.
    pub(crate) ring_dx: std::cell::RefCell<Option<Vec<i64>>>,
    /// [arm B′] While a second reverse is read for the medium's covector alone ([`holonics_engine::field::ring::RingRows::consumers`]): the
    /// reverse ends once that covector is fetched.
    pub(crate) dx_only: std::cell::Cell<bool>,
    /// [measurement, §16.21] While the held rows' currents are read: the regions' answer starts, the rows read region by
    /// region, and the batch's current covectors a tick `[h][t][2n]` where read with a return.
    pub(crate) row_questions: std::cell::RefCell<Option<Vec<usize>>>,
    pub(crate) row_out: std::cell::RefCell<Vec<Vec<RowCurrent>>>,
    pub(crate) row_cov: std::cell::RefCell<Option<Vec<Vec<i64>>>>,
    pub(crate) held_cells: std::cell::RefCell<Vec<i128>>,
    /// While the ticks are read: each region's tick reads, region by region.
    pub(crate) tick_reads: std::cell::RefCell<Option<Vec<Vec<TickRead>>>>,
    /// [measurement] While the carry circles' gates are read: each circle's `|γ|` sum, then its `ℓ ≥ 0` count,
    /// then the reads (`2C + 1` words, [`CarryGates`]), summed over the batches from each tick's forward.
    pub(crate) carry_gates: std::cell::RefCell<Option<Vec<u128>>>,
    /// [measurement, §16.42] While a near field is read: the named sites of the batch's one region, and each one's near field
    /// by offset at every kept tick and head.
    pub(crate) near_sites: std::cell::RefCell<Option<Vec<usize>>>,
    pub(crate) near_out: std::cell::RefCell<Vec<NearOffsets>>,
    /// [measurement, §16.44] While the blanks' clocks are read: the named sites of the batch's one region, and each one's
    /// clocks by tick.
    pub(crate) clock_sites: std::cell::RefCell<Option<Vec<usize>>>,
    pub(crate) clock_out: std::cell::RefCell<Vec<BlankClocks>>,
    /// The host's wall time between marks, by name (`FIELD_PHASES`), no stream synchronized.
    pub(crate) phases: Option<std::cell::RefCell<(Instant, std::collections::BTreeMap<&'static str, (u64, u128)>)>>,
    /// [measurement] Each phase's timed card ns (launches, copies, takes, zeroings) when also profiled, and the
    /// profile's running total at the last mark.
    pub(crate) phase_card: std::cell::RefCell<(u128, std::collections::BTreeMap<&'static str, u128>)>,
    /// [realization] While the training path reads its faces at their classes
    /// ([`Realization::read_and_return_at_class`]): set, and each region's open sites' `(m_c, T)` gathered on the card.
    pub(crate) narrow: std::cell::Cell<bool>,
    pub(crate) narrow_out: std::cell::RefCell<Vec<Vec<Option<(u128, u128)>>>>,
    /// [measurement] While the charts are read by stage
    /// ([`Realization::read_tick_charts`]): each region's open sites' chart rows at each tick's opening and after the last tick.
    pub(crate) tick_charts: std::cell::RefCell<Option<Vec<Vec<Vec<i32>>>>>,
    /// [measurement] While the lane powers are read by stage ([`Realization::read_tick_scales`]): each
    /// region's open sites' lane scales at each tick's opening and after the last tick.
    pub(crate) tick_scales: std::cell::RefCell<Option<Vec<Vec<Vec<i128>>>>>,
    /// [measurement] While her tension is read ([`Realization::read_strand_tension`]): each region's open sites' rows by tick in tick
    /// order, of the pair chart `r̂′` (`tick_pairs`) and of the covector each tick's reverse receives (`tick_lambdas`); `lambda_raw` holds the
    /// batch's whole covector a tick in the reverse's order until the batch's regions take their rows.
    pub(crate) tick_pairs: std::cell::RefCell<Option<Vec<Vec<Vec<i32>>>>>,
    pub(crate) tick_lambdas: std::cell::RefCell<Option<Vec<Vec<Vec<i64>>>>>,
    /// The same two at each region's known sites (the sites no place leaves open: a strand's known stream), where her tension is read.
    pub(crate) known_pairs: std::cell::RefCell<Option<Vec<Vec<Vec<i32>>>>>,
    pub(crate) known_lambdas: std::cell::RefCell<Option<Vec<Vec<Vec<i64>>>>>,
    pub(crate) lambda_raw: std::cell::RefCell<Vec<Vec<i64>>>,
    /// [measurement; P57 item 1] The last phase marked, which a trace's launches are read under.
    pub(crate) last_mark: std::cell::Cell<&'static str>,
    /// [realization] While the training path reads the opening's codes
    /// ([`Realization::read_and_return_opening`]): set, and each region's opening code at every compared place.
    pub(crate) opening_wanted: std::cell::Cell<bool>,
    pub(crate) opening_out: std::cell::RefCell<Vec<Vec<Option<i64>>>>,
    /// The batch being staged holds passages read by two streams (`Region::strand`, staged as their known stream's
    /// sites and then as many open places): each of its regions' count of sites that can be heard, its known stream's. Empty where the
    /// batch holds none; set by the run for the batch it stages ([`Resident::run`]).
    pub(crate) strand_heard: std::cell::RefCell<Vec<u32>>,
    /// The same counts over every region of the run being made (`Resident::run`'s group of strands), from which each batch takes its own.
    pub(crate) strand_run: std::cell::RefCell<Vec<u32>>,
    /// The batch being staged: each strand's open places read and not compared
    /// (`holonics_engine::field::UNCOMPARED`), weight zero in the reverse; empty where none is. Set by the run for the batch it stages.
    pub(crate) strand_skip: std::cell::RefCell<Vec<Vec<bool>>>,
    /// The same over every region of the run being made, from which each batch takes its own.
    pub(crate) strand_skip_run: std::cell::RefCell<Vec<Vec<bool>>>,
    /// The batch being staged: each strand's stretch starts (`Region::stretches`), empty where none is joined; and the
    /// same over every region of the run being made.
    pub(crate) strand_stretch: std::cell::RefCell<Vec<Vec<u32>>>,
    pub(crate) strand_stretch_run: std::cell::RefCell<Vec<Vec<u32>>>,
    /// Each strand region's acts' spans (`Region::acts`), the batch's and the run's, for the fovea's prior.
    pub(crate) strand_acts: std::cell::RefCell<Vec<Vec<(usize, usize, usize)>>>,
    pub(crate) strand_acts_run: std::cell::RefCell<Vec<Vec<(usize, usize, usize)>>>,
    /// The fovea's prior's covector, summed over a run's batches.
    pub(crate) prior_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// The fovea's kinds' slopes' and biases' covector, summed over a run's batches.
    pub(crate) weigh_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// The fovea's switch's covector, summed over a run's batches.
    pub(crate) switch_cov: std::cell::RefCell<Option<Vec<i128>>>,
    /// Where the switch's bias is split or the key carries its gain, the batch's sites inside
    /// an act and each act's open sites `[start, end)`, from its forward for its reverse.
    pub(crate) switch_layout: std::cell::RefCell<Option<(Vec<bool>, Vec<(u32, u32)>)>>,
    /// Each act's terms for the key's gain, kept from the reverse for the learner.
    pub(crate) switch_rows_out: std::cell::RefCell<Vec<holonics_engine::field::fovea::SwitchRow>>,
    /// [the record of the two streams §15] Whether the group a run reads takes the row of the second site before (`Region::second`): the
    /// second bit of the known stream's word (`FieldWords::before`), set by [`Resident::run`] for the run of that group.
    pub(crate) second_run: std::cell::Cell<bool>,
    /// The cavity's kept forward of the strand batch being read (the standing moments' operands, the cavity moments and their two sides),
    /// which the batch's reverse returns the open places' moments through; taken when the batch ends.
    pub(crate) strand_cavity: std::cell::RefCell<Option<StrandBase<'c>>>,
    /// The rings' second fades of the run being made ([`SecondFade`]); none where the field holds none.
    pub(crate) second_fade: std::cell::Cell<Option<SecondFade>>,
}

impl<'c> Resident<'c> {
    /// Load the field's image; a batch's stores take the card's free memory at its open less the
    /// margin, kept under the 12 GB the runs keep the board to.
    pub fn open(card: &'c Card) -> std::result::Result<Self, CardError> {
        card.current()?;
        let module = Module::load_ptx(IMAGE)?;
        let memory = card.census().memory;
        let (free, total) = (memory.free_bytes as u64, memory.total_bytes as u64);
        let used = total.saturating_sub(free);
        // [realization] a run may leave
        // room on the board for a reader beside it (`FIELD_ROOM_GIB`, whole GiB; none where unset): its batches are cut to the budget
        // that remains, and every sum is schedule-free, so the bits are the same (a section's lines reproduce with and without it).
        let room = std::env::var("FIELD_ROOM_GIB").ok().and_then(|v| v.parse::<u64>().ok()).map_or(0, |g| g.saturating_mul(1024u64.pow(3)));
        let budget = free.min(BOARD_CEILING.saturating_sub(used)).saturating_sub(MARGIN).saturating_sub(room);
        Ok(Self { card, module, budget, strand_heard: Default::default(), strand_run: Default::default(), strand_skip: Default::default(), strand_skip_run: Default::default(), strand_stretch: Default::default(), strand_stretch_run: Default::default(), strand_acts: Default::default(), strand_acts_run: Default::default(), prior_cov: Default::default(), weigh_cov: Default::default(), switch_cov: Default::default(), switch_layout: Default::default(), switch_rows_out: Default::default(), second_run: Default::default(), strand_cavity: Default::default(), second_fade: Default::default(), times: FieldTimes::default(), profile: None, head: Default::default(), tick: Default::default(), last_ns: Default::default(), outer_maxima: Default::default(), units: Default::default(), #[cfg(test)] unfilled: Default::default(), #[cfg(feature = "ruler-bits")] bits: Default::default(), pools: Default::default(), held_questions: Default::default(), covector_shares: Default::default(), heard_cov: Default::default(), chart_cov: Default::default(), facet: Default::default(), fovea_cov: Default::default(), fovea_run: Default::default(), fovea_key: Default::default(), fovea_slip: Default::default(), fovea_fig: Default::default(), walk_kept: Default::default(), walk_cov: Default::default(), ring_cov: Default::default(), ring_written: Default::default(), ring_dx: Default::default(), dx_only: Default::default(), row_questions: Default::default(), row_out: Default::default(), row_cov: Default::default(), held_cells: Default::default(), tick_reads: Default::default(), carry_gates: Default::default(), near_sites: Default::default(), near_out: Default::default(), clock_sites: Default::default(), clock_out: Default::default(), phases: None, phase_card: Default::default(), narrow: Default::default(), narrow_out: Default::default(), last_mark: std::cell::Cell::new("open"), tick_charts: Default::default(), tick_scales: Default::default(), tick_pairs: Default::default(), tick_lambdas: Default::default(), known_pairs: Default::default(), known_lambdas: Default::default(), lambda_raw: Default::default(), opening_wanted: Default::default(), opening_out: Default::default() })
    }

    /// The octets a batch's weight and contact stores may take.
    pub fn budget(&self) -> u64 {
        self.budget
    }

    /// A buffer of at least `len` elements, contents undefined (`Pooled`).
    #[track_caller]
    pub(crate) fn take<T: Poolable>(&self, len: usize) -> std::result::Result<Pooled<'c, T>, CardError> {
        self.take_with(len, true, std::panic::Location::caller().line())
    }

    /// [`take`](Self::take), `wide` where a kept buffer longer than twice the class may serve it.
    pub(crate) fn take_with<T: Poolable>(&self, len: usize, wide: bool, line: u32) -> std::result::Result<Pooled<'c, T>, CardError> {
        let cap = size_class(len.max(1));
        let size = core::mem::size_of::<T>();
        let mut pools = self.pools.borrow_mut();
        // [realization] The block first (`Pools`' note): the length asked in whole memset words, as a range. The first request
        // that is a visible share of the budget opens the block.
        let fit = len.max(1).div_ceil(4) * 4;
        let need = (fit * size) as u64;
        if pools.block.is_none() && !pools.block_refused && need.saturating_mul(BLOCK_SMALL) >= self.budget {
            self.open_block(&mut pools);
        }
        let mut refused = None;
        let ranged = match pools.block.as_mut() {
            Some(block) => match block.ranges.take(need, need.saturating_mul(BLOCK_SMALL) < block.ranges.size()) {
                Some(start) => match self.card.span::<T>(&block.octets, block.base + start, fit) {
                    Ok(span) => Some((start, span)),
                    Err(error) => {
                        block.ranges.give(start, need);
                        return Err(error);
                    }
                },
                None => {
                    refused = Some(block.ranges.room());
                    None
                }
            },
            None => None,
        };
        if let Some((start, span)) = ranged {
            let held = Ranges::grains(need);
            (pools.live, pools.in_block) = (pools.live + held, pools.in_block + held);
            *pools.live_by_line.entry(line).or_insert(0) += held;
            if let Some(profile) = &self.profile {
                let mut p = profile.borrow_mut();
                p.pool.entry((line, (cap * size) as u64)).or_insert([0; 5])[0] += 1;
                if pools.live > p.pool_peak.0 {
                    p.peak_phase = self.last_mark.get();
                    p.peak_by_line = pools.live_by_line.iter().filter(|(_, v)| **v > 0).map(|(l, v)| (*l, *v)).collect();
                }
                p.pool_peak = (p.pool_peak.0.max(pools.live), self.budget);
                let slot = p.phase_peak.entry(self.last_mark.get()).or_insert(0);
                *slot = (*slot).max(pools.live);
                (p.block[1], p.block[2]) = (p.block[1] + 1, p.block[2].max(pools.in_block));
            }
            return Ok(Pooled { buf: Some((fit, span)), range: Some(start), pools: self.pools.clone(), line });
        }
        if let (Some((free, longest)), Some(profile)) = (refused, &self.profile) {
            let mut p = profile.borrow_mut();
            // (the block's refusals: their count and octets, and the free octets and the longest free range at the one that left the most free)
            (p.block[3], p.block[4]) = (p.block[3] + 1, p.block[4] + need);
            if free >= p.block[5] {
                (p.block[5], p.block[6]) = (free, longest);
            }
        }
        // What the block did not hold is the kept buffers' and the driver's, whose budget is what the block left of the batch's.
        let budget = self.budget.saturating_sub(pools.block.as_ref().map_or(0, |b| b.ranges.size()));
        let outside = |pools: &Pools<'c>| pools.live - pools.in_block + pools.retained;
        // A kept buffer of the class or the next ones up to twice it serves the request (the
        // least such), and the budget is kept by freeing the largest kept buffers one at a time, not every kept buffer at
        // once: the profile read 33,780 allocations taking 12.2 s of a 94 s training read, a batch's buffers of varied
        // classes missing an exact class and a trim freeing every kept buffer the next batch then allocated again.
        let hit = {
            let list = T::list(&mut pools);
            list.iter().enumerate().filter(|(_, (c, _))| *c >= cap && *c <= 2 * cap).min_by_key(|(_, (c, _))| *c).map(|(i, _)| i).map(|i| list.swap_remove(i))
        };
        let (mut frees, mut freed) = (0u64, 0u64);
        // [realization] **A kept buffer longer than the class serves a plain take that the
        // budget would otherwise pay for with a free.** The counted read of 100 sections (sections 2,001 to 2,100 of the store
        // trainer's run 2) found the face covector's block (`dz`, 160 MiB) and the clock's skins (`sk`, 448 MiB), both `i128`,
        // taken in turn within each batch and never live together: 5 of `dz`'s 300 takes and 98 of `sk`'s 400 hit, and each
        // miss freed the other's kept buffer (294 frees of 465 MB on average at `dz`, 278 of 172 MB at `sk`), because the live
        // set, the other's kept buffer and the new one passed the budget, and the other's buffer was more than twice `dz`'s
        // class. Freeing what the last section did not take first, or holding a section's set, would not answer it: both are
        // taken in every section, and the budget cannot hold both kept beside the live set. Taking the kept buffer as it is
        // moves its octets from kept to live, so live plus kept stays as it was, under the budget. A zeroed take keeps the
        // twice-class bound, so its zeroing stays its class's.
        let mut widened = false;
        let missed;
        let entry = match hit {
            Some(entry) => {
                missed = false;
                pools.retained = pools.retained.saturating_sub((entry.0 * size) as u64);
                entry
            }
            None => {
                let octets = (cap * size) as u64;
                let longer = if wide && outside(&pools) + octets > budget {
                    let list = T::list(&mut pools);
                    list.iter().enumerate().filter(|(_, (c, _))| *c >= cap).min_by_key(|(_, (c, _))| *c).map(|(i, _)| i).map(|i| list.swap_remove(i))
                } else {
                    None
                };
                match longer {
                    Some(entry) => {
                        (missed, widened) = (false, true);
                        pools.retained = pools.retained.saturating_sub((entry.0 * size) as u64);
                        entry
                    }
                    None => {
                        missed = true;
                        if let Some(profile) = &self.profile {
                            let mut p = profile.borrow_mut();
                            let over = (outside(&pools) + octets).saturating_sub(budget);
                            let slot = p.pool_pressure.entry((line, octets)).or_insert([0; 4]);
                            (slot[0], slot[1], slot[2], slot[3]) = (slot[0] + 1, slot[1] + u128::from(pools.live), slot[2] + u128::from(pools.retained), slot[3] + u128::from(over));
                        }
                        while outside(&pools) + octets > budget && pools.retained > 0 {
                            let before = pools.retained;
                            let class = pools.free_largest();
                            if let Some(profile) = &self.profile {
                                *profile.borrow_mut().pool_freed.entry(class).or_insert(0) += 1;
                            }
                            (frees, freed) = (frees + 1, freed + before.saturating_sub(pools.retained));
                        }
                        (cap, self.card.alloc::<T>(cap)?)
                    }
                }
            }
        };
        if let Some(profile) = &self.profile {
            let mut p = profile.borrow_mut();
            let slot = p.pool.entry((line, (cap * size) as u64)).or_insert([0; 5]);
            slot[if widened { 4 } else { usize::from(missed) }] += 1;
            (slot[2], slot[3]) = (slot[2] + frees, slot[3] + freed);
        }
        pools.live += (entry.0 * size) as u64;
        *pools.live_by_line.entry(line).or_insert(0) += (entry.0 * size) as u64;
        if let Some(profile) = &self.profile {
            let mut p = profile.borrow_mut();
            // [measurement; G143] At each new peak of the live set: the phase it stood in (the last mark) and the live octets by take site.
            if pools.live > p.pool_peak.0 {
                p.peak_phase = self.last_mark.get();
                p.peak_by_line = pools.live_by_line.iter().filter(|(_, v)| **v > 0).map(|(l, v)| (*l, *v)).collect();
            }
            p.pool_peak = (p.pool_peak.0.max(pools.live), self.budget);
            let slot = p.phase_peak.entry(self.last_mark.get()).or_insert(0);
            *slot = (*slot).max(pools.live);
        }
        Ok(Pooled { buf: Some((entry.0, core::mem::ManuallyDrop::new(entry.1))), range: None, pools: self.pools.clone(), line })
    }

    /// Open the card's block ([`Pools`]' note): every kept buffer released, then one allocation of the batch's budget and half the
    /// margin, less what the driver's live buffers hold. Half the margin, because the margin stood for what a batch's counted stores
    /// leave out and for the classes' excess, and a range has no class (`agent-inferred`; the profile's `FIELD_PROFILE_BLOCK` reads
    /// the block's peak and what it refused). Where the driver refuses the block, the kept buffers serve as before.
    fn open_block(&self, pools: &mut Pools<'c>) {
        while pools.free_largest() > 0 {}
        let size = (self.budget + MARGIN / 2).saturating_sub(pools.live) / BLOCK_GRAIN * BLOCK_GRAIN;
        match self.card.alloc::<u8>(size as usize) {
            Ok(octets) if size > BLOCK_GRAIN => {
                let base = (BLOCK_GRAIN - octets.device_ptr() % BLOCK_GRAIN) % BLOCK_GRAIN;
                let ranges = Ranges::new(size - base);
                if let Some(profile) = &self.profile {
                    profile.borrow_mut().block[0] = ranges.size();
                }
                pools.block = Some(Block { octets, base, ranges });
            }
            _ => pools.block_refused = true,
        }
    }

    /// [`take`](Self::take) with every element zero.
    #[track_caller]
    pub(crate) fn take_zeroed<T: Poolable>(&self, len: usize) -> std::result::Result<Pooled<'c, T>, CardError> {
        let line = std::panic::Location::caller().line();
        let buffer = self.take_with::<T>(len, false, line)?;
        let octets = buffer.len() * core::mem::size_of::<T>();
        // [measurement] When profiled, the zeroing timed alone by its call site.
        let started = self.profile.as_ref().map(|_| {
            let _ = self.card.synchronize();
            Instant::now()
        });
        self.card.zero_octets(&*buffer, 0, octets)?;
        if let (Some(profile), Some(started)) = (&self.profile, started) {
            let _ = self.card.synchronize();
            let ns = started.elapsed().as_nanos();
            let mut p = profile.borrow_mut();
            let z = p.zeroed.entry(line).or_insert((0, 0, 0));
            (z.0, z.1, z.2) = (z.0 + 1, z.1 + ns, z.2 + octets as u128);
        }
        Ok(buffer)
    }

    /// [`take`](Self::take) holding `values` (a synchronous transfer: complete when this returns).
    pub(crate) fn take_up<T: Poolable>(&self, values: &[T]) -> std::result::Result<Pooled<'c, T>, CardError> {
        let buffer = self.take::<T>(values.len())?;
        self.card.write(&*buffer, 0, values)?;
        Ok(buffer)
    }

    pub(crate) fn launch(&self, entry: &'static str, grid: u32, block: u32, params: &mut [*mut c_void]) -> Result<()> {
        self.launch_shared(entry, grid, block, 0, params)
    }

    /// A launch with `shared` octets of the block's dynamic shared memory.
    pub(crate) fn launch_shared(&self, entry: &'static str, grid: u32, block: u32, shared: u32, params: &mut [*mut c_void]) -> Result<()> {
        self.launch_grid(entry, Dim3::x(grid.max(1)), block, shared, params)
    }

    /// A launch over a grid of `grid` blocks of `block` threads and `shared` octets of dynamic shared memory.
    pub(crate) fn launch_grid(&self, entry: &'static str, grid: Dim3, block: u32, shared: u32, params: &mut [*mut c_void]) -> Result<()> {
        self.card.current().map_err(device)?;
        let function = self.module.function(entry).map_err(|e| device(e.into()))?;
        let started = match &self.profile {
            Some(_) => {
                self.card.synchronize().map_err(device)?;
                Some(Instant::now())
            }
            None => None,
        };
        function.launch_on_shared(self.card.stream(), grid, Dim3 { x: block, y: 1, z: 1 }, shared, params).map_err(|e| device(e.into()))?;
        if let (Some(profile), Some(started)) = (&self.profile, started) {
            self.card.synchronize().map_err(device)?;
            let mut p = profile.borrow_mut();
            let slot = p.kernels.entry(entry).or_insert((0, 0));
            slot.0 += 1;
            slot.1 += started.elapsed().as_nanos();
            p.timed_ns += started.elapsed().as_nanos();
            self.last_ns.set(started.elapsed().as_nanos());
            *p.threads.entry(entry).or_insert(0) += u128::from(grid.x) * u128::from(grid.y) * u128::from(grid.z) * u128::from(block);
            if let Some(h) = self.head.get() {
                let slot = p.by_head.entry((entry, h)).or_insert((0, 0));
                slot.0 += 1;
                slot.1 += started.elapsed().as_nanos();
            }
            if let Some(k) = self.tick.get() {
                let slot = p.by_tick.entry((entry, k)).or_insert((0, 0));
                slot.0 += 1;
                slot.1 += started.elapsed().as_nanos();
            }
            if p.trace_on && p.trace.len() < TRACE_LAUNCHES {
                let ns = started.elapsed().as_nanos();
                p.trace.push(LaunchRecord { run: self.times.returns + self.times.reads, phase: self.last_mark.get(), entry, grid: [grid.x, grid.y, grid.z], block, shared, ns, head: self.head.get() });
                if !p.attributes.contains_key(&(entry, block, shared)) {
                    let a = EntryAttributes {
                        registers: function.num_regs().map_err(|e| device(e.into()))?,
                        static_shared: function.static_shared_bytes().map_err(|e| device(e.into()))?,
                        local: function.local_size_bytes().map_err(|e| device(e.into()))?,
                        max_threads: function.max_threads_per_block().map_err(|e| device(e.into()))?,
                        blocks_a_multiprocessor: function.active_blocks_per_multiprocessor(block, shared).map_err(|e| device(e.into()))?,
                    };
                    p.attributes.insert((entry, block, shared), a);
                }
            }
        }
        Ok(())
    }

    /// A grid striding `cells` with one thread a cell.
    pub(crate) fn cells(cells: u64) -> u32 {
        cells.div_ceil(THREADS as u64).clamp(1, 65_535) as u32
    }

    /// A grid striding `rows` with one warp a row.
    pub(crate) fn warps(rows: u64) -> u32 {
        rows.div_ceil((THREADS / 32) as u64).clamp(1, 1 << 20) as u32
    }

    /// A grid of blocks of `per_block` warps, one warp a row.
    /// [realization] A tile-form map's grid (`map_tile` in `kernels/field.cu`): a block a tile of 64 outputs by 64 sites.
    pub(crate) fn map_grid(outs: usize, sites: usize) -> u32 {
        (outs as u64).div_ceil(64).saturating_mul((sites as u64).div_ceil(64)).clamp(1, 65_535) as u32
    }

    pub(crate) fn rows_grid(rows: u64, per_block: u64) -> u32 {
        rows.div_ceil(per_block).clamp(1, 1 << 20) as u32
    }


    /// A field's material, rings, skins and exponential uploaded once a run, and the words that read them; a tower's packets'
    /// field reads the fine field's resident exponential (`shared_face`). Returns the words, the buffers they point into and
    /// the octets of the resident face this upload holds.
    pub(crate) fn upload(&self, field: &Constitution, shared_face: Option<u64>) -> Result<(Words, Upload<'c>, u64)> {
        let d = field.declaration;
        // The closed face has no card realization yet.
        if d.closed > 0 {
            return Err(TowerError::Refused("a field with closed characters has no card realization yet (hnn-field-v14c is the host forward's)"));
        }
        // The walkers ([`holonics_engine::field::walkers`]) run on the card with their scan on
        // the host, under the vote alone: their offers are the vote's bins, which the fovea's budget holds (`HeardJoin::Fovea`).
        if field.walkers.is_some() && !field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea) {
            return Err(TowerError::Refused("walkers on the card without the fovea's budget (the vote's bins) are not built"));
        }
        let l = field.layout();
        let mut ring_off = Vec::new();
        let mut ring_n = Vec::new();
        let mut phasor = Vec::new();
        for (n, ring) in field.rings() {
            ring_off.push((phasor.len() / 2) as u64);
            ring_n.push(*n as u64);
            for &(re, im) in ring {
                phasor.extend([re, im]);
            }
        }
        // A field with no turned slot still uploads one word, so every buffer has an address.
        if phasor.is_empty() {
            phasor.extend([0, 0]);
            ring_off.push(0);
            ring_n.push(1);
        }
        // The skin decays, `[slot][d]` with stride the reach (one word where no slot is turned).
        let mut decay: Vec<i64> = field.decays().iter().flatten().copied().collect();
        if decay.is_empty() {
            decay.push(0);
        }

        // The skins `[h][d][n]` on 32 bits for the exposure's vector loads (eight modes a head; a still head's is the
        // exact 1).
        let mut decay_t: Vec<u32> = Vec::new();
        if d.modes == 8 {
            let (frames, still_sets, reach) = (d.frames, d.still, d.reach);
            let per_set = frames - still_sets;
            for h in 0..d.heads {
                let set = h % frames;
                let not_turned = set < still_sets;
                for gap in 0..reach {
                    for l in 0..8usize {
                        let v = if not_turned { 1 } else { decay[(l * per_set + set - still_sets) * reach + gap] };
                        decay_t.push(u32::try_from(v).map_err(|_| TowerError::Refused("a skin decay outside 32 bits"))?);
                    }
                }
            }
        }
        if decay_t.is_empty() {
            decay_t.push(0);
        }
        let roots: Vec<u64> = field.exponential().roots().iter().map(|&r| u64::try_from(r).map_err(|_| TowerError::Refused("the exponential's roots lie below 2^63"))).collect::<Result<_>>()?;
        // The material, the skin, the rings and the exponential's roots go up in one transfer.
        let mut pack = Packed::default();
        let (theta_at, decay_at, phasor_at, ring_off_at, ring_n_at, roots_at) = (pack.put(&field.theta), pack.put(&decay), pack.put(&phasor), pack.put(&ring_off), pack.put(&ring_n), pack.put(&roots));
        // Each turned ring's skin denominator and rate of fade, one word where no slot is turned.
        let slots = field.rings().len();
        let skin_k: Vec<i128> = if slots == 0 { vec![1] } else { field.skin_denominators() };
        let skin_b: Vec<i128> = if slots == 0 { vec![0] } else { (0..slots).map(|slot| field.skin_rate(slot)).collect() };
        let (skin_k_at, skin_b_at) = (pack.put(&skin_k), pack.put(&skin_b));
        // The rings' second decays, skin denominators and rates of fade, where they hold them.
        let second_at = if d.twin {
            let decay2: Vec<i64> = field.twin_decays().iter().flatten().copied().collect();
            let skin_b2: Vec<i128> = (0..slots).map(|slot| field.skin_rate_with(true, slot)).collect();
            Some((pack.put(&decay2), pack.put(field.twin_skin_denominators()), pack.put(&skin_b2)))
        } else {
            None
        };
        let decay_t_at = pack.put(&decay_t);
        // The temperatures' fine roots, past the resident face's sixteen (§16.12).
        let fine: Vec<u64> = field.fine_exponential().roots()[roots.len()..].iter().map(|&r| u64::try_from(r).map_err(|_| TowerError::Refused("the exponential's roots lie below 2^63"))).collect::<Result<_>>()?;
        let fine_at = pack.put(&fine);
        let run_pack = self.timed(Kind::Copy, || self.take_up(&pack.bytes)).map_err(device)?;
        let run_base = run_pack.device_ptr();
        self.second_fade.set(second_at.map(|(decay, skin_k, skin_b)| SecondFade { decay: run_base + decay, skin_k: run_base + skin_k, skin_b: run_base + skin_b, ..SecondFade::default() }));
        if d.contacts % 2 != 0 {
            return Err(TowerError::Refused("a field's contacts are complex pairs (an even count)"));
        }
        if 2 * d.modes as u32 > CONTACT_SPAN {
            return Err(TowerError::Refused("the card's contact carries a span of at most 32 entries (16 modes a head)"));
        }
        // The crowds' slots a receiver keeps (two an octave `2^level < reach`, from the octave of four).
        if d.modes > MAX_MODES {
            return Err(TowerError::Refused("the card's rows carry at most 16 modes a head"));
        }
        // The tick's return is built on the host, its card realization owed: a field with it is refused
        // here, so no card pass reads it as the built tick.
        if d.junction {
            return Err(TowerError::Refused("the junction's return has no card realization yet (the host's is the reference)"));
        }
        // The lane leak is built on the host, its card realization next: a field with it is refused here, so no
        // card pass reads it as the built tick.
        if d.lane_leak {
            return Err(TowerError::Refused("the lane leak has no card realization yet (the host's is the reference)"));
        }
        // [measurement; G161] The read's mirror at uniform strength is a host reading only.
        if field.mirror_strength.is_some() {
            return Err(TowerError::Refused("the read's mirror at uniform strength is a host reading, with no card realization"));
        }
        // [measurement; G176] The release's mark at a strength is a host ruler only.
        if field.mark.is_some() {
            return Err(TowerError::Refused("the release's mark at a strength is a host ruler, with no card realization"));
        }
        let slots = crowd_slots(d.reach);
        if slots > MAX_CROWD_SLOTS {
            return Err(TowerError::Refused("the declaration's reach holds more crowds than a warp keeps (32)"));
        }
        // The exponential's resident face: `2^digits` words, held beside the batches and counted
        // against the same budget.
        let face_octets = Some(roots.len()).filter(|&digits| digits < 61).map(|digits| 8u64 << digits).filter(|&o| o < self.budget).ok_or(TowerError::Refused("the exponential's resident face passes the card's batch budget"))?;
        let face_octets = if shared_face.is_some() { 0 } else { face_octets };
        let face = match shared_face {
            Some(_) => None,
            None => Some(self.timed(Kind::Alloc, || self.take::<u64>(1usize << roots.len())).map_err(device)?),
        };
        // The pairs met, one word a head (a reading: their sum is the run's count, each the head's own).
        let met = self.timed(Kind::Alloc, || self.take_zeroed::<u64>(d.heads)).map_err(device)?;
        let reach = |start: usize, len: usize| field.theta[start..start + len].iter().map(|v| v.unsigned_abs() as u64).max().unwrap_or(0);
        let (dw, m, n, f, a, heads) = (d.width, d.complex(), d.modes, d.contacts, d.alphabet, d.heads);
        let m2 = 2 * m;
        let ln2 = field.ln2();
        let mut words = Words {
            d: dw as u32,
            h: heads as u32,
            n: n as u32,
            still: d.still as u32,
            f: f as u32,
            a: a as u32,
            frames: d.frames as u32,
            lanes: d.lanes as u32,
            beta: d.score_shift(),
            ctrits: d.class_trits() as u32,
            nclasses: d.classes() as u32,
            dsbits: d.contact_return_bits(),
            m: m as u32,
            m2: m2 as u32,
            span: (2 * n) as u32,
            digits: roots.len() as u32,
            slots: slots as u32,
            band: band_bits(d.class_trits()),
            ln2_lo: ln2 as u64,
            ln2_hi: (ln2 >> 64) as u64,
            theta: run_base + theta_at,
            enc: l.enc as u64,
            enc_before: l.before as u64,
            enc_after: l.after as u64,
            q: l.q as u64,
            q_bias: l.q_bias as u64,
            v: l.v as u64,
            v_bias: l.v_bias as u64,
            out: l.out as u64,
            out_bias: l.out_bias as u64,
            wa: l.a as u64,
            a_bias: l.a_bias as u64,
            wb: l.b as u64,
            b_bias: l.b_bias as u64,
            w: l.w as u64,
            w_bias: l.w_bias as u64,
            read: l.read as u64,
            read_bias: l.read_bias as u64,
            rq: reach(l.q, m2 * dw),
            rv: reach(l.v, m2 * dw),
            rout: reach(l.out, dw * m2),
            ra: reach(l.a, f * dw),
            rg: reach(l.carry, 2 * d.carry * dw),
            wg: l.carry as u64,
            wgb: l.carry_bias as u64,
            carry: d.carry as u64,
            // The pump's chart (`2C` rows of `D`, zero long and so zero where the circles are not pumped).
            pump: u64::from(d.pump),
            wp: l.pump as u64,
            wpb: l.pump_bias as u64,
            rp: reach(l.pump, 2 * d.carry * usize::from(d.pump) * dw),
            // The triads' chart (`6J` rows of `D`) and return (`D` rows of `2J`), their reaches over the
            // families as the host's `Reaches` reads them (zero long, and so zero, where `J = 0`).
            triads: d.triads as u64,
            wt: l.triad as u64,
            wtb: l.triad_bias as u64,
            rt: reach(l.triad, d.triad_legs() * d.triads * dw),
            wtr: l.w_triad as u64,
            rwt: reach(l.w_triad, dw * 2 * d.triads),
            crossing: u64::from(d.crossing) + u64::from(d.triad_key),
            rb: reach(l.b, f * dw),
            rw: reach(l.w, dw * f),
            rread: reach(l.read, dw * dw),
            phasor: run_base + phasor_at,
            ring_off: run_base + ring_off_at,
            ring_n: run_base + ring_n_at,
            skin_k: run_base + skin_k_at,
            skin_b: run_base + skin_b_at,
            decay: run_base + decay_at,
            decay_t: run_base + decay_t_at,
            dreach: d.reach as u64,
            roots: run_base + roots_at,
            met: met.device_ptr(),
            temper_at: l.temper as u64,
            friction_at: if d.friction { l.friction as u64 } else { u64::MAX },
            gate_at: if d.friction_gate { l.friction_gate as u64 } else { u64::MAX },
            fade_rate_at: if d.fade_rate { l.fade_rate as u64 } else { u64::MAX },
            rgate: if d.friction_gate { reach(l.friction_gate, d.heads * dw) } else { 0 },
            fgate: 0,
            dfgate: 0,
            fine_roots: run_base + fine_at,
            probe: l.probe as u64,
            probe_bias: l.probe_bias as u64,
            rprobe: reach(l.probe, m2 * dw),
            paced: d.paced_heads() as u32,
            pace_at: l.pace as u64,
            pi_lo: field.half_turn() as u64,
            pi_hi: (field.half_turn() >> 64) as u64,
            per_blank: u64::from(field.per_blank_clock),
            depth: d.depth as u64,
            bare_stretch: u64::from(field.bare_stretch),
            // [the ring record §4] The strengths `α_b`, read from the uploaded material at the second read (`run` sets the shares there).
            mark_at: l.mark as u64,
            // (one more than two bits where every site hears only what stands before it: the strand's odd contacts also facing the past,
            // and the row of the site after reading the second site before, the run's group's word, `Resident::second_run`)
            before: match field.ruler_far {
                3 => 1 + 2 * u64::from(self.second_run.get()),
                9 => 2 + 2 * u64::from(self.second_run.get()),
                _ => 0,
            },
            ..Words::default()
        };
        // The exponential's resident face, read once by its own loop on the card (a tower's packets read the fine field's).
        match (&face, shared_face) {
            (Some(face), _) => {
                let mut face_ptr = face.device_ptr();
                self.launch("field_exponential", Self::cells(1u64 << roots.len()), THREADS, &mut [arg(&mut words), arg(&mut face_ptr)])?;
                words.face = face_ptr;
            }
            (None, Some(shared)) => words.face = shared,
            (None, None) => unreachable!("a face is made where none is shared"),
        }
        // [realization] Each family's unit read from the material as it is uploaded ([`Resident::units`]).
        {
            let mut table = std::collections::HashMap::new();
            for &(start, len, _) in &l.families {
                let block = &field.theta[start..start + len];
                let held = block.iter().fold(0u32, |o, &v| o | v.unsigned_abs());
                let shift = if held == 0 { 0 } else { held.trailing_zeros() };
                let most = block.iter().map(|&v| (v >> shift).unsigned_abs()).max().unwrap_or(0);
                table.insert(start as u64, (shift, if most <= TC_TWO { 2 } else { 4 }));
            }
            // The materials of the last few uploads (a section uploads the fine field and its level's), the oldest released.
            let mut units = self.units.borrow_mut();
            units.retain(|(at, _)| *at != words.theta);
            units.push_back((words.theta, table));
            while units.len() > UNIT_TABLES {
                units.pop_front();
            }
        }
        Ok((words, Upload { _pack: run_pack, _face: face, met }, face_octets))
    }

    /// Each region's faces (and their logits when `logits`) and, when `returning`, the covector
    /// over the regions; with `keep`, the still heads' last-tick weight rows of those sites of the one
    /// region read ([`Realization::read_landmarks`]).
    #[allow(clippy::type_complexity)]
    /// A run of regions through the card: each region's faces and readings and, where it returns, the section's covector (both reads' mean
    /// where the field reads twice, [`Constitution::both_reads_mean`]).
    ///
    /// [definition] **A section holding known streams** ([`Region::before`]): its
    /// regions of the law run as they did, and its known streams run as a second group under the known stream's forward (`FieldWords::before`: one
    /// read, the level unheard), which is a batch's word, so the groups are a schedule and every sum meets at the covector's grain. Where the
    /// field reads twice a known stream's one read stands for both (the host's `Constitution::returned`): its covector enters the sum twice
    /// before the mean. The faces and the training path's words stand in the regions' own order. A ruler's forward and the readings take
    /// regions of one kind.
    #[allow(clippy::type_complexity)]
    pub(crate) fn run(&mut self, field: &Constitution, regions: &[Region], returning: bool, logits: bool, keep: Option<&[usize]>) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Option<Vec<i64>>>>, Vec<i128>, Rows, Vec<Vec<u64>>)> {
        // A passage read as its consecutive stretches is a strand's alone (the host refuses it elsewhere).
        if regions.iter().any(|r| r.stretches.is_some() && !r.strand) {
            return Err(TowerError::Refused("stretches on a region not read by two streams"));
        }
        if !regions.iter().any(|r| r.before || r.strand) {
            let (faces, read_logits, g, rows, echoes) = self.run_one(field, regions, returning, logits, keep)?;
            return Ok((faces, read_logits, field.both_reads_mean(g), rows, echoes));
        }
        // A reading of passages read by two streams alone (every region a strand's) runs as its one group with the reading
        // kept (the charts by stage at its open places, `Resident::read_tick_charts`): the card's own pass in place of the CPU's for a ruler.
        let strand_reading = logits && regions.iter().all(|r| r.strand);
        if field.ruler_far != 0 || (logits && !strand_reading) || keep.is_some() {
            return Err(TowerError::Refused("a section holding known streams is read and returned under the law; a ruler's forward and the readings take regions of one kind"));
        }
        let n = regions.len();
        // [the record of the two streams §9] The one-sided groups are cut again by the word `past` (`Region::past`): its regions run under the
        // forward whose odd strand contacts face the past (`FieldWords::before` at two, the host's ruler at `9`).
        let law: Vec<usize> = (0..n).filter(|&r| !regions[r].before && !regions[r].strand).collect();
        // [definition] **A passage read by two streams on the card** (`Region::strand`, the host's
        // `Constitution::strand_pass`): staged as its known stream's sites and then as many open places, each carrying the class it is compared
        // with, under the known stream's forward (`FieldWords::before`, `site_place`, `region_heard`). Its faces are the open places', none at
        // the first place.
        if (0..n).any(|r| regions[r].strand && (regions[r].unresolved.iter().any(|&u| u) || regions[r].faces.iter().any(Option::is_some) || regions[r].locked.iter().any(|&l| l) || regions[r].echo.iter().any(Option::is_some) || regions[r].port.is_some())) {
            return Err(TowerError::Refused("a passage read by two streams whose sites are not all known, or that has a port"));
        }
        // [the record of the two streams §9 and §15] The one-sided regions are cut by their words into groups, each run under the known
        // stream's forward with its own word (`FieldWords::before`: the odd contacts facing the past, the host's ruler at `9`; the row of
        // the site after reading the second site before, `Resident::second_run`): known streams, then passages read by two streams.
        struct Group {
            at: Vec<usize>,
            strand: bool,
            past: bool,
            second: bool,
            staged: Vec<(Vec<usize>, Vec<bool>)>,
        }
        let mut groups: Vec<Group> = Vec::new();
        for strand in [false, true] {
            for past in [false, true] {
                for second in [false, true] {
                    let at: Vec<usize> = (0..n).filter(|&r| (if strand { regions[r].strand } else { regions[r].before && !regions[r].strand }) && regions[r].past == past && regions[r].second == second).collect();
                    if at.is_empty() {
                        continue;
                    }
                    // A place read and not compared stages a class of the alphabet and takes weight zero (`strand_skip`).
                    let staged = if strand { at.iter().map(|&r| (regions[r].classes.iter().chain(regions[r].targets.unwrap_or(regions[r].classes)).map(|&c| if c == UNCOMPARED { 0 } else { c }).collect(), (0..2 * regions[r].classes.len()).map(|t| t >= regions[r].classes.len()).collect())).collect() } else { Vec::new() };
                    groups.push(Group { at, strand, past, second, staged });
                }
            }
        }
        let law_regions: Vec<Region> = law.iter().map(|&r| regions[r]).collect();
        let (narrow_from, opening_from) = (self.narrow_out.borrow().len(), self.opening_out.borrow().len());
        let mut faces: Vec<Vec<Option<TowerFace>>> = vec![Vec::new(); n];
        let mut rows: Rows = vec![Vec::new(); n];
        let mut echoes: Vec<Vec<u64>> = vec![Vec::new(); n];
        let mut g = if returning { vec![0i128; field.material_len()] } else { Vec::new() };
        let times: i128 = if field.declaration.mark { 2 } else { 1 };
        let mut order: Vec<usize> = Vec::with_capacity(n);
        for k in 0..=groups.len() {
            // (the law's regions first, then each one-sided group)
            let group = k.checked_sub(1).map(|k| &groups[k]);
            let at: &[usize] = group.map_or(&law, |gr| &gr.at);
            if at.is_empty() {
                continue;
            }
            order.extend_from_slice(at);
            let views: Vec<Region> = match group {
                None => law_regions.clone(),
                Some(gr) if gr.strand => gr.staged.iter().map(|(c, u)| Region { acts: None, classes: c, unresolved: u, faces: &[], locked: &[], echo: &[], domain: None, port: None, before: false, strand: false, past: false, second: false, targets: None, stretches: None }).collect(),
                Some(gr) => gr.at.iter().map(|&r| Region { before: false, past: false, second: false, ..regions[r] }).collect(),
            };
            let heard: Vec<u32> = group.filter(|gr| gr.strand).map_or(Vec::new(), |gr| gr.at.iter().map(|&r| regions[r].classes.len() as u32).collect());
            let ruled = group.map(|gr| {
                let mut f = field.clone();
                f.ruler_far = if gr.past { 9 } else { 3 };
                f
            });
            let (f, weight) = (ruled.as_ref().unwrap_or(field), if group.is_some() { times } else { 1 });
            let two = !heard.is_empty();
            let (narrow_group, opening_group) = (self.narrow_out.borrow().len(), self.opening_out.borrow().len());
            if two {
                *self.strand_run.borrow_mut() = heard.clone();
                let skips: Vec<Vec<bool>> = group.map_or(Vec::new(), |gr| gr.at.iter().map(|&r| regions[r].targets.map_or(Vec::new(), |t| t.iter().map(|&c| c == UNCOMPARED).collect())).collect());
                if skips.iter().any(|s| s.iter().any(|&b| b)) {
                    *self.strand_skip_run.borrow_mut() = skips;
                }
                let stretches: Vec<Vec<u32>> = group.map_or(Vec::new(), |gr| gr.at.iter().map(|&r| regions[r].stretches.map_or(Vec::new(), |s| s.iter().map(|&p| p as u32).collect())).collect());
                if stretches.iter().any(|s| !s.is_empty()) {
                    *self.strand_stretch_run.borrow_mut() = stretches;
                }
                let acts: Vec<Vec<(usize, usize, usize)>> = group.map_or(Vec::new(), |gr| gr.at.iter().map(|&r| regions[r].acts.map_or(Vec::new(), <[(usize, usize, usize)]>::to_vec)).collect());
                if acts.iter().any(|s| !s.is_empty()) {
                    *self.strand_acts_run.borrow_mut() = acts;
                }
            }
            self.second_run.set(group.is_some_and(|gr| gr.second));
            let ran = self.run_one(f, &views, returning, strand_reading && group.is_some_and(|gr| gr.strand), None);
            self.strand_run.borrow_mut().clear();
            self.strand_skip_run.borrow_mut().clear();
            self.strand_stretch_run.borrow_mut().clear();
            self.strand_acts_run.borrow_mut().clear();
            self.second_run.set(false);
            let (mut gf, _, gg, gr, ge) = ran?;
            if two {
                // An open place stands `heard` sites past the known site of its place: a region's faces and the training path's words are
                // its open places', one a place and none at the first; the opening's codes are the known stream's places'.
                for (k, face) in gf.iter_mut().enumerate() {
                    let h = heard[k] as usize;
                    *face = (0..h).map(|t| if t == 0 { None } else { face[h + t].take() }).collect();
                }
                let mut narrow = self.narrow_out.borrow_mut();
                if narrow.len() == narrow_group + views.len() {
                    // None at a place read and not compared, as the host's `faces_at_class` reads it.
                    let targets: Vec<Option<&[usize]>> = group.map_or(Vec::new(), |gr| gr.at.iter().map(|&r| regions[r].targets).collect());
                    for (k, row) in narrow[narrow_group..].iter_mut().enumerate() {
                        let h = heard[k] as usize;
                        let compared = |t: usize| targets.get(k).copied().flatten().is_none_or(|tg| tg[t] != UNCOMPARED);
                        *row = (0..h).map(|t| if t == 0 || !compared(t) { None } else { row[h + t] }).collect();
                    }
                }
                let mut opening = self.opening_out.borrow_mut();
                if opening.len() == opening_group + views.len() {
                    for (k, row) in opening[opening_group..].iter_mut().enumerate() {
                        row.truncate(heard[k] as usize);
                    }
                }
            }
            for (k, face) in gf.into_iter().enumerate() {
                faces[at[k]] = face;
            }
            if gr.len() == views.len() {
                for (k, row) in gr.into_iter().enumerate() {
                    rows[at[k]] = row;
                }
            }
            if ge.len() == views.len() {
                for (k, echo) in ge.into_iter().enumerate() {
                    echoes[at[k]] = echo;
                }
            }
            for (x, &y) in g.iter_mut().zip(&gg) {
                *x += weight * y;
            }
        }
        // The training path's words by region (`narrow_out`, `opening_out`) were gathered group by group: set in the regions' order.
        fn placed<T: Default>(out: &std::cell::RefCell<Vec<T>>, from: usize, order: &[usize]) {
            let mut out = out.borrow_mut();
            if out.len() != from + order.len() {
                return;
            }
            let gathered: Vec<T> = out.drain(from..).collect();
            let mut set: Vec<T> = (0..order.len()).map(|_| T::default()).collect();
            for (k, item) in gathered.into_iter().enumerate() {
                set[order[k]] = item;
            }
            out.extend(set);
        }
        placed(&self.narrow_out, narrow_from, &order);
        placed(&self.opening_out, opening_from, &order);
        Ok((faces, Vec::new(), field.both_reads_mean(g), rows, echoes))
    }

    /// One group's run ([`Resident::run`]): regions of one kind, the covector as the reads returned it (the mean is the caller's).
    #[allow(clippy::type_complexity)]
    fn run_one(&mut self, field: &Constitution, regions: &[Region], returning: bool, logits: bool, keep: Option<&[usize]>) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Option<Vec<i64>>>>, Vec<i128>, Rows, Vec<Vec<u64>>)> {
        let d = field.declaration;
        // [the strand's two streams] The run's passages read by two streams, each staged as its known stream's sites and then as many open
        // places (`Resident::strand_run`): a place is a known site's, so the reach is asked of the passage.
        let strands: Vec<u32> = {
            let s = self.strand_run.borrow();
            if s.len() == regions.len() { s.clone() } else { Vec::new() }
        };
        for (k, region) in regions.iter().enumerate() {
            if region.classes.len() != region.unresolved.len() || region.classes.len() < 2 {
                return Err(TowerError::Refused("a region needs one class and one resolution a site, and two sites to meet"));
            }
            if strands.get(k).map_or(region.classes.len(), |&n| n as usize) > d.reach {
                return Err(TowerError::Refused("a region past the field's reach, where its frames would repeat"));
            }
            if region.classes.iter().any(|&c| c >= d.alphabet) {
                return Err(TowerError::Refused("a region's class outside the field's alphabet"));
            }
            if !region.faces.is_empty() && region.faces.len() != region.classes.len() {
                return Err(TowerError::Refused("a region's carried faces that are not one a site"));
            }
            if region.faces.iter().flatten().any(|face| face.is_empty() || face.iter().any(|&(c, w)| c as usize >= d.alphabet || w > 1 << STATE_BITS)) {
                return Err(TowerError::Refused("a carried face that is empty, or whose class is outside the alphabet or share past one"));
            }
            if !region.locked.is_empty() && (region.locked.len() != region.classes.len() || (0..region.classes.len()).any(|t| region.locked[t] && region.faces.get(t).and_then(Option::as_ref).is_none())) {
                return Err(TowerError::Refused("a region's locks that are not one a site, or a lock on a site that carries no face"));
            }
            if !region.echo.is_empty() && region.echo.len() != region.classes.len() {
                return Err(TowerError::Refused("a region's echoes that are not one a site"));
            }
            if region.echo.iter().flatten().any(|e| e.logits.len() != d.alphabet) {
                return Err(TowerError::Refused("an echo whose logits are not one a class"));
            }
        }
        // [measurement] **A ruler's forward on the card** (the host's `Constitution::ruler_far`). At `3`
        // (the known stream: every site hears only what stands before it, `FieldWords::before`) and at `4` the level is not heard and the field reads
        // once, as the host's `Constitution::pass` does; the level's material takes no covector, so the run is the unlevelled field's and its covector
        // stands over the level's material as zeros. The far fields at `1` and `2` are the host's alone.
        if !matches!(field.ruler_far, 0 | 3 | 4 | 9) {
            return Err(TowerError::Refused("a ruler's forward other than the known stream's (3, 9) and the unlevelled one (4) is a host reading, with no card realization"));
        }
        // [the record of the two streams §11] A run of passages read by two streams on a tower that carries its one-sided block hears the
        // level (the host's `Constitution::scale_forward_before`): the level stays, its words under the known stream's.
        let strand_level = !self.strand_run.borrow().is_empty() && field.scale.as_deref().is_some_and(|s| s.before_offsets(d.width).is_some());
        if field.ruler_far >= 3 && field.scale.is_some() && !strand_level {
            let mut unlevelled = field.clone();
            unlevelled.scale = None;
            let (faces, read_logits, mut g, rows, echoes) = self.run_one(&unlevelled, regions, returning, logits, keep)?;
            if returning {
                g.resize(field.material_len(), 0);
            }
            return Ok((faces, read_logits, g, rows, echoes));
        }
        self.mark("outside_the_card");
        let card = self.card;
        let started = Instant::now();
        let l = field.layout();
        let (mut words, upload, face_octets) = self.upload(field, None)?;
        // [measurement] The material's upload (it reads the state the section before left).
        self.mark("material_upload");
        // A tower's packets' level, uploaded beside the fine field once a run.
        let mut tower = match field.scale.as_deref() {
            Some(s) => Some(self.tower_run(field, s, words.face, returning, if strand_level { words.before } else { 0 })?),
            None => None,
        };
        let met = &upload.met;
        let heads = d.heads;
        let g = if returning { Some(self.timed(Kind::Alloc, || self.take_zeroed::<i128>(l.len)).map_err(device)?) } else { None };
        words.gcov = g.as_ref().map_or(0, |g| g.device_ptr());
        // Where the rings hold their fades, the kernels add each ring's fade covector into the covector's own entries.
        words.gfade = if d.fade { g.as_ref().map_or(0, |g| g.device_ptr() + 16 * l.fade as u64) } else { 0 };
        // And each ring's second fade's, where they hold them.
        if let Some(mut s) = self.second_fade.get() {
            s.gfade = g.as_ref().map_or(0, |g| g.device_ptr() + 16 * l.twin_fade as u64);
            self.second_fade.set(Some(s));
        }
        // The batches: whole regions in order, each batch's every allocation within the budget.
        // A landmark read stores one tick's weights beside a read's carriers; a logits read keeps every tick
        // and its shares (the echo's round trips, §15.3).
        // [G145] A level's epochs are at most its places, so its field is sized at the places, beside the fine chart at the split, the
        // epochs' harmonic blocks (restricted and returned) and each place's harmonics and epoch.
        let towered = field.scale.as_deref().map(|s| (s.coarse.declaration, s.harmonics));
        let octets = |sites: usize| {
            read_octets(&d, returning, logits, sites)
                + if keep.is_some() { 8 * (heads * sites * sites) as u64 } else { 0 }
                + towered.map_or(0, |(cd, h)| read_octets(&cd, returning, false, sites) + 20 * (sites * d.width) as u64 + 16 * (sites * h * d.width) as u64 + 8 * (sites * h) as u64 + 8 * sites as u64)
        };
        let lengths: Vec<usize> = regions.iter().map(|r| r.classes.len()).collect();
        if let Some(profile) = &self.profile {
            let mut p = profile.borrow_mut();
            if p.trace_on && p.trace.len() < TRACE_LAUNCHES {
                p.trace_regions.push((self.times.returns + self.times.reads, lengths.clone()));
            }
        }
        // The clock's skins at the support stride: each region's own need, its definite sites read (the fine level only;
        // the tower's packets keep no store).
        let definite: Vec<usize> = regions.iter().map(definite_sites).collect();
        let skins: Vec<u64> = lengths.iter().zip(&definite).map(|(&n, &dd)| skin_octets(&d, n, dd).0).collect();
        let needs: Vec<u64> = lengths.iter().zip(&skins).map(|(&n, &sk)| octets(n) + sk).collect();
        // A pooled buffer is at most a quarter longer than asked (its size class), so the batches are cut at four
        // fifths of the budget.
        let cut = (self.budget - face_octets) / 5 * 4;
        self.times.batch_cut = cut;
        let batches = batches_of(&lengths, &needs, cut)?;
        if keep.is_some() && (regions.len() != 1 || returning) {
            return Err(TowerError::Refused("the weight rows are read from one region's forward"));
        }
        let mut faces: Vec<Vec<Option<TowerFace>>> = Vec::with_capacity(regions.len());
        let mut read_logits: Vec<Vec<Option<Vec<i64>>>> = Vec::new();
        let mut echoes: Vec<Vec<u64>> = Vec::new();
        let mut rows = Rows::new();
        for batch in batches {
            if batch.is_empty() {
                continue;
            }
            let peak = needs[batch.clone()].iter().sum::<u64>();
            self.times.peak_store = self.times.peak_store.max(peak);
            let store = skins[batch.clone()].iter().sum::<u64>();
            let entries = batch.clone().map(|r| (lengths[r] * (2 * (NEAR - 1) + definite[r])) as u64).sum::<u64>();
            let dense = lengths[batch.clone()].iter().map(|&n| (n * n) as u64).sum::<u64>();
            let t = &mut self.times;
            (t.skin_entry_octets, t.skin_site_octets, t.clock_site_octets) = (skin_octets(&d, 0, 0).1, skin_octets(&d, 0, 0).2, skin_octets(&d, 0, 0).3);
            t.skin_store = t.skin_store.max(store);
            (t.skin_entries, t.skin_dense_pairs) = (t.skin_entries + u128::from(entries), t.skin_dense_pairs + u128::from(dense));
            if entries > t.skin_peak_entries {
                (t.skin_peak_entries, t.skin_peak_pairs) = (entries, dense);
            }
            self.times.batches += 1;
            *self.strand_heard.borrow_mut() = if strands.is_empty() { Vec::new() } else { strands[batch.clone()].to_vec() };
            *self.strand_skip.borrow_mut() = {
                let all = self.strand_skip_run.borrow();
                if all.len() == regions.len() { all[batch.clone()].to_vec() } else { Vec::new() }
            };
            *self.strand_stretch.borrow_mut() = {
                let all = self.strand_stretch_run.borrow();
                if all.len() == regions.len() { all[batch.clone()].to_vec() } else { Vec::new() }
            };
            *self.strand_acts.borrow_mut() = {
                let all = self.strand_acts_run.borrow();
                if all.len() == regions.len() { all[batch.clone()].to_vec() } else { Vec::new() }
            };
            self.mark("run_setup");
            // [definition] **The field that reads twice** (the host's `Constitution::pass`): the batch's
            // first read is the built read with no readings, and leaves each silent site's shares of its face on the card (`field_mark_shares`);
            // the second read opens each silent site on its mark and is the batch's read, its faces and readings the field's. [G180] Where the run
            // returns, both reads return into the one covector (the host's `Constitution::returned` with `Forward::first`), halved once below. A region's
            // marks are its own first read's, so the two reads run batch by batch. [realization] Both stand on one base
            // (`batch_base`): what comes before the opening is formed once a batch.
            let mut base = self.batch_base(field, &regions[batch.clone()], &mut words, tower.as_mut(), returning)?;
            // [measurement] A ruler's forward at `3` or `4` is one read (the host's `Constitution::pass`).
            let (f, z, r, e) = if d.mark && field.ruler_far < 3 {
                let mut shares = None;
                self.batch(field, &regions[batch.clone()], batch.start, &mut words, &mut base, g.as_deref(), false, None, tower.as_mut(), Some(&mut shares))?;
                let shares = shares.ok_or(TowerError::Refused("a field's first read that left no shares for its marks"))?;
                self.mark("mark_first_read");
                words.mark_share = shares.device_ptr();
                let read = self.batch(field, &regions[batch.clone()], batch.start, &mut words, &mut base, g.as_deref(), logits, keep, tower.as_mut(), None);
                words.mark_share = 0;
                drop(shares);
                read?
            } else {
                self.batch(field, &regions[batch.clone()], batch.start, &mut words, &mut base, g.as_deref(), logits, keep, tower.as_mut(), None)?
            };
            drop(base);
            self.strand_heard.borrow_mut().clear();
            self.strand_skip.borrow_mut().clear();
            self.strand_stretch.borrow_mut().clear();
            self.strand_acts.borrow_mut().clear();
            self.strand_cavity.borrow_mut().take();
            self.mark("batch_drop_and_collect");
            faces.extend(f);
            read_logits.extend(z);
            rows.extend(r);
            echoes.extend(e);
        }
        let mut g = match g {
            Some(g) => self.timed(Kind::Copy, || card.fetch_range(&g, 0, l.len)).map_err(device)?,
            None => Vec::new(),
        };
        // [measurement] The covector's fetch.
        self.mark("covector_fetch");
        // The heard rows' gate covector past the card's material (`Constitution::heard_at`), where the batch formed one.
        let heard_cov = self.heard_cov.borrow_mut().take();
        // A tower's covector over its whole material: the fine field's, the packets' field's and the glue's.
        if let (Some(tr), Some(s), true) = (tower.as_ref(), field.scale.as_deref(), returning) {
            if let (Some(cg), Some(gg)) = (tr.cg.as_ref(), tr.gg.as_ref()) {
                g.extend(self.timed(Kind::Copy, || card.fetch_range(cg, 0, s.coarse.theta.len())).map_err(device)?);
                g.extend(self.timed(Kind::Copy, || card.fetch_range(gg, 0, s.glue.len())).map_err(device)?);
                // The level's face's covector, formed on the host beside the card, into its own blocks of the glue.
                if let Some(fg) = tr.face_g.as_ref() {
                    let at = g.len() - s.glue.len();
                    for (slot, &v) in g[at..].iter_mut().zip(fg) {
                        *slot += v;
                    }
                }
            }
        }
        if let (Some(cov), Some(at), true) = (heard_cov, field.heard_at(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        // The chart's columns' covector after the heard rows'.
        let chart_cov = self.chart_cov.borrow_mut().take();
        if let (Some(cov), Some(at), true) = (chart_cov, field.chart_at(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        // The fovea's map's covector, last.
        let fovea_cov = self.fovea_cov.borrow_mut().take();
        if let (Some(cov), Some(at), true) = (fovea_cov, field.fovea_at(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        // and its prior's, after the maps, and its kinds' slopes and biases after the prior
        let prior_cov = self.prior_cov.borrow_mut().take();
        if let (Some(cov), Some(at), Some(f), true) = (prior_cov, field.fovea_at(), field.fovea.as_ref(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at + f.k.len()..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        let switch_cov = self.switch_cov.borrow_mut().take();
        if let (Some(cov), Some(at), Some(f), true) = (switch_cov, field.fovea_at(), field.fovea.as_ref(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at + f.k.len() + f.prior.len() + f.weigh.len()..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        // and the ring's rows' covector, at their own material (the host's `RingRows::returned`)
        let ring_cov = self.ring_cov.borrow_mut().take();
        if let (Some(cov), Some(at), true) = (ring_cov, field.ring_at(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        // and the walkers' rows' covector, at their own material (the host's `WalkerRows::returned`)
        let walk_cov = self.walk_cov.borrow_mut().take();
        if let (Some(cov), Some(at), true) = (walk_cov, field.walkers_at(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        let weigh_cov = self.weigh_cov.borrow_mut().take();
        if let (Some(cov), Some(at), Some(f), true) = (weigh_cov, field.fovea_at(), field.fovea.as_ref(), returning) {
            g.resize(field.material_len(), 0);
            for (slot, v) in g[at + f.k.len() + f.prior.len()..].iter_mut().zip(cov) {
                *slot += v;
            }
        }
        // [definition] Where the field reads twice, the run's covector is both reads' over every batch, released
        // by one bit once, the host's own law (`Constitution::both_reads_mean`), so it is the two reads' mean on any partition; unchanged for a field that
        // reads once. The release is the caller's (`Resident::run`), once over every group of the section.
        let met_by_head = self.timed(Kind::Copy, || card.fetch_range(met, 0, heads)).map_err(device)?;
        let met = met_by_head.iter().map(|&m| u128::from(m)).sum::<u128>();
        if keep.is_some() {
            // A landmark read is a reading of a release's last state, counted apart.
            self.times.landmarks += 1;
            self.times.landmark_ns += started.elapsed().as_nanos();
            return Ok((faces, read_logits, g, rows, echoes));
        }
        self.times.pairs += met;
        if let Some(profile) = &self.profile {
            let mut p = profile.borrow_mut();
            if p.pairs_by_head.len() < heads {
                p.pairs_by_head.resize(heads, 0);
            }
            for (h, &m) in met_by_head.iter().enumerate() {
                p.pairs_by_head[h] += u128::from(m);
            }
        }
        if returning {
            self.times.returns += 1;
            self.times.return_ns += started.elapsed().as_nanos();
        } else {
            self.times.reads += 1;
            self.times.read_ns += started.elapsed().as_nanos();
        }
        // [measurement] The run's end: the next run's `outside_the_card` is the host's time between runs.
        self.mark("run_end");
        Ok((faces, read_logits, g, rows, echoes))
    }

    /// A batch's site and region tables uploaded in one transfer, its status word and its faces' buffer, and the words
    /// that read them (the host's tables kept beside them for the reverse and the readings).
    pub(crate) fn stage(&self, regions: &[Region], a: usize, dw: usize, declaration: &Declaration, words: &mut Words) -> Result<Staged<'c>> {
        // The batch's sites, region by region, and the carried mixtures as one list a site.
        // [realization] Each region's lists are built on its own core and then
        // joined in region order, so every list is the regions' lists one after another, the same words as the one-thread walk; only the
        // offsets (`region_off`, `region_eoff`, `region_soff`, `dstart`, `ostart`, `mix_off`) are prefixes over the regions before.
        let any_echo = regions.iter().any(|r| r.echo.iter().any(Option::is_some));
        // [E] The cut rooms' windows, each site's row computed or not (every site of an uncut region); kept whole where the field has carry
        // circles (the host's `Declaration::room_window`, the one owner of the cut's admission).
        let windows: Vec<Option<Vec<bool>>> = regions.iter().map(|r| declaration.room_window(r)).collect();
        let (per_blank, bare) = (words.per_blank != 0, words.bare_stretch != 0);
        let blank_read: Vec<u8> = regions
            .iter()
            .flat_map(|r| {
                let silent = |t: usize| r.unresolved[t] && r.faces.get(t).and_then(Option::as_ref).is_none();
                let s = r.classes.len();
                let stretch = if per_blank { s } else { (0..s).rev().find(|&t| !silent(t)).map_or(0, |last| last + 1) };
                // Under the bare stretch no place past the last arrival reads a face, its first among them.
                let read_to = if bare && !per_blank { stretch } else { stretch + 1 };
                (0..s).map(move |t| u8::from(silent(t) && t < read_to))
            })
            .collect();
        // [the known stream] A region's first site has nothing before it: it meets no source and its current is zero (the host's tick under
        // `Sided::Before`), which is a row not computed.
        let before = words.before != 0;
        // [the strand's two streams] The batch's passages read by two streams (`Resident::strand_heard`): a region staged as `heard` known
        // sites and then as many open places, each at the place of the known site of its index less `heard`. An open place at the first
        // place has nothing before it, as the known stream's first site: its row is not computed, and it is not compared (weight zero).
        let heard: Vec<u32> = {
            let h = self.strand_heard.borrow();
            if h.len() == regions.len() { h.clone() } else { Vec::new() }
        };
        let first_place = |r: usize, t: usize| t == 0 || heard.get(r).is_some_and(|&n| t == n as usize);
        let computed: Vec<u8> = if before || windows.iter().any(Option::is_some) { regions.iter().zip(&windows).enumerate().flat_map(|(k, (r, w))| (0..r.classes.len()).map(move |t| (k, t, w))).map(|(k, t, w)| u8::from(w.as_ref().is_none_or(|w| w[t]) && !(before && first_place(k, t)))).collect() } else { Vec::new() };
        // One region's lists: its sites' rows, its definite sites and its open ones by place (§15.9: an open receiver hears every definite
        // site, and a definite source is heard by every open one), its echoes (§15.3) and its carried mixtures, `mix_off` counted from the
        // region's own first mixture.
        #[derive(Default)]
        struct RegionLists {
            classes: Vec<u32>,
            unresolved: Vec<u8>,
            definite: Vec<u8>,
            dlist: Vec<u32>,
            olist: Vec<u32>,
            echo_has: Vec<u8>,
            echo_b: Vec<u64>,
            echo_logits: Vec<i64>,
            mix_class: Vec<u32>,
            mix_share: Vec<u32>,
            mix_off: Vec<u32>,
        }
        let parts: Vec<RegionLists> = regions
            .par_iter()
            .zip(windows.par_iter())
            .map(|(region, window)| {
                let s = region.classes.len();
                let mut l = RegionLists { classes: Vec::with_capacity(s), unresolved: Vec::with_capacity(s), definite: Vec::with_capacity(s), echo_has: Vec::with_capacity(s), echo_b: Vec::with_capacity(s), mix_off: Vec::with_capacity(s), ..Default::default() };
                for t in 0..s {
                    l.classes.push(region.classes[t] as u32);
                    l.unresolved.push(u8::from(region.unresolved[t]));
                    let carried = region.faces.get(t).and_then(Option::as_ref).is_some();
                    let is_definite = (!region.unresolved[t] && !carried) || region.locked.get(t).copied().unwrap_or(false);
                    l.definite.push(u8::from(is_definite));
                    if is_definite {
                        l.dlist.push(t as u32);
                    } else if window.as_ref().is_none_or(|w| w[t]) {
                        // [E] A definite source is heard by every open receiver its region computes (the host's `Constitution::tick`
                        // skips the rest), so the receivers its return walks are those alone.
                        l.olist.push(t as u32);
                    }
                    match region.echo.get(t).and_then(Option::as_ref) {
                        Some(e) => {
                            l.echo_has.push(1u8);
                            l.echo_b.push(e.b);
                            l.echo_logits.extend_from_slice(&e.logits);
                        }
                        None => {
                            l.echo_has.push(0u8);
                            l.echo_b.push(0u64);
                            // (the logits are read only where a site carries an echo, so a batch with none keeps none)
                            if any_echo {
                                l.echo_logits.extend(std::iter::repeat_n(0i64, a));
                            }
                        }
                    }
                    for &(c, w) in region.faces.get(t).and_then(Option::as_ref).into_iter().flatten() {
                        l.mix_class.push(c);
                        l.mix_share.push(w);
                    }
                    l.mix_off.push(l.mix_class.len() as u32);
                }
                l
            })
            .collect();
        let sites = regions.iter().map(|r| r.classes.len()).sum::<usize>();
        let mixtures = parts.iter().map(|l| l.mix_class.len()).sum::<usize>();
        let mut site_region = Vec::with_capacity(sites);
        let mut site_pos = Vec::with_capacity(sites);
        let mut region_off = Vec::with_capacity(regions.len() + 1);
        region_off.push(0u32);
        let mut region_eoff = Vec::with_capacity(regions.len());
        // The skins' support stride: each region's prefix of `S_r K_r`, and their sum.
        let (mut region_soff, mut skin_entries) = (Vec::<u64>::with_capacity(regions.len() + 1), 0usize);
        let mut classes = Vec::with_capacity(sites);
        let mut unresolved = Vec::with_capacity(sites);
        // A definite site (§14.1): known (resolved, carrying no mixture) or locked (a foil).
        let mut definite = Vec::with_capacity(sites);
        // Each site's echo (§15.3): its `B`, and its logits a class (zero where none).
        let (mut echo_has, mut echo_b, mut echo_logits) = (Vec::with_capacity(sites), Vec::with_capacity(sites), Vec::new());
        let (mut mix_off, mut mix_class, mut mix_share) = (Vec::with_capacity(sites + 1), Vec::with_capacity(mixtures), Vec::with_capacity(mixtures));
        mix_off.push(0u32);
        let mut pairs = 0usize;
        let (mut dlist, mut dstart, mut olist, mut ostart) = (Vec::<u32>::new(), Vec::<u32>::with_capacity(regions.len() + 1), Vec::<u32>::new(), Vec::<u32>::with_capacity(regions.len() + 1));
        // Each site's region's weight in the joint code (§16.23, `Region::weight`), for the reverse.
        let mut site_weight: Vec<(u64, u64)> = Vec::with_capacity(sites);
        // An open place read and not compared (`Resident::strand_skip`) takes weight zero, as the first place does.
        let skip: Vec<Vec<bool>> = {
            let k = self.strand_skip.borrow();
            if k.len() == regions.len() { k.clone() } else { Vec::new() }
        };
        for (r, (region, l)) in regions.iter().zip(parts).enumerate() {
            let s = region.classes.len();
            let weight = region.weight();
            let skipped = |t: usize| heard.get(r).is_some_and(|&n| t >= n as usize && skip.get(r).and_then(|k| k.get(t - n as usize)).copied().unwrap_or(false));
            site_weight.extend((0..s).map(|t| if heard.get(r).is_some_and(|&n| t == n as usize) || skipped(t) { (0, 1) } else { weight }));
            region_eoff.push(pairs as u64);
            pairs += s * s;
            region_soff.push(skin_entries as u64);
            dstart.push(dlist.len() as u32);
            ostart.push(olist.len() as u32);
            site_region.extend(std::iter::repeat_n(r as u32, s));
            site_pos.extend(0..s as u32);
            classes.extend_from_slice(&l.classes);
            unresolved.extend_from_slice(&l.unresolved);
            definite.extend_from_slice(&l.definite);
            let definites = l.dlist.len();
            dlist.extend_from_slice(&l.dlist);
            olist.extend_from_slice(&l.olist);
            echo_has.extend_from_slice(&l.echo_has);
            echo_b.extend_from_slice(&l.echo_b);
            echo_logits.extend_from_slice(&l.echo_logits);
            let before = mix_class.len() as u32;
            mix_off.extend(l.mix_off.iter().map(|&o| before + o));
            mix_class.extend_from_slice(&l.mix_class);
            mix_share.extend_from_slice(&l.mix_share);
            region_off.push(site_region.len() as u32);
            // The region's support stride `K_r = NEAR_SLOTS + D_r` a row (the clock's skins).
            skin_entries += s * (2 * (NEAR - 1) + definites);
        }
        region_soff.push(skin_entries as u64);
        let sites = site_region.len();
        dstart.push(dlist.len() as u32);
        ostart.push(olist.len() as u32);
        if dlist.is_empty() {
            dlist.push(0);
        }
        if olist.is_empty() {
            olist.push(0);
        }
        if echo_logits.is_empty() {
            echo_logits.push(0i64);
        }
        // A batch with no carried site still uploads one word, so every buffer has an address.
        let (mix_class_up, mix_share_up) = if mix_class.is_empty() { (vec![0u32], vec![0u32]) } else { (mix_class.clone(), mix_share.clone()) };
        // The batch's site and region tables go up in one transfer.
        // [measurement] The batch's lists and tables, built from its regions and the declaration alone.
        self.mark("stage_lists");
        let mut pack = Packed::default();
        let site_region_at = pack.put(&site_region);
        let site_pos_at = pack.put(&site_pos);
        let region_off_at = pack.put(&region_off);
        let region_eoff_at = pack.put(&region_eoff);
        let classes_at = pack.put(&classes);
        let unresolved_at = pack.put(&unresolved);
        let definite_at = pack.put(&definite);
        let computed_at = (!computed.is_empty()).then(|| pack.put(&computed));
        let blank_read_at = pack.put(&blank_read);
        let echo_has_at = pack.put(&echo_has);
        let echo_b_at = pack.put(&echo_b);
        let echo_logits_at = pack.put(&echo_logits);
        let mix_off_at = pack.put(&mix_off);
        let mix_class_at = pack.put(&mix_class_up);
        let mix_share_at = pack.put(&mix_share_up);
        let (dlist_at, dstart_at, olist_at, ostart_at) = (pack.put(&dlist), pack.put(&dstart), pack.put(&olist), pack.put(&ostart));
        let region_soff_at = pack.put(&region_soff);
        // [the strand's two streams] Each site's place and each region's heard sites, where the batch holds a strand.
        let strand_at = (!heard.is_empty()).then(|| {
            let place: Vec<u32> = regions.iter().zip(&heard).flat_map(|(r, &n)| (0..r.classes.len() as u32).map(move |t| if t >= n { t - n } else { t })).collect();
            (pack.put(&place), pack.put(&heard))
        });
        // Each open place's stretch start in a joined passage (`FieldWords::site_stretch`): the last start at or before its place.
        let stretch_at = {
            let starts = self.strand_stretch.borrow();
            (!heard.is_empty() && starts.len() == regions.len() && starts.iter().any(|s| !s.is_empty())).then(|| {
                let at: Vec<u32> = regions
                    .iter()
                    .zip(&heard)
                    .zip(starts.iter())
                    .flat_map(|((r, &n), s)| (0..r.classes.len() as u32).map(move |t| if t >= n { let p = t - n; s.iter().copied().take_while(|&b| b <= p).last().unwrap_or(0) } else { 0 }))
                    .collect();
                pack.put(&at)
            })
        };
        // The moment modes' map (the moment kernels' `cmap`, `moment_modes`), for the clock's fill.
        let d = declaration;
        let mcmap: Vec<u32> = (0..d.heads).filter(|&h| d.carries_moment(h)).flat_map(|h| (0..d.modes).map(move |li| (h * d.modes + li) as u32 | if d.is_depth(h) { 1 << 31 } else { 0 })).collect();
        let mcmap_at = pack.put(if mcmap.is_empty() { &[0u32][..] } else { &mcmap[..] });
        let tables = self.timed(Kind::Copy, || self.take_up(&pack.bytes)).map_err(device)?;
        self.mark("stage_pack_upload");
        let base = tables.device_ptr();
        let status = self.timed(Kind::Alloc, || self.take_zeroed::<u32>(1)).map_err(device)?;
        let x = self.timed(Kind::Alloc, || self.take::<i64>(sites * dw)).map_err(device)?;
        words.t = sites as u32;
        words.r = regions.len() as u32;
        words.pairs = pairs as u64;
        words.site_region = base + site_region_at;
        words.site_pos = base + site_pos_at;
        words.region_off = base + region_off_at;
        words.region_eoff = base + region_eoff_at;
        words.classes = base + classes_at;
        words.unresolved = base + unresolved_at;
        words.definite = base + definite_at;
        words.computed = computed_at.map_or(0, |at| base + at);
        words.blank_read = base + blank_read_at;
        words.echo_has = base + echo_has_at;
        words.echo_b = base + echo_b_at;
        words.echo_logits = base + echo_logits_at;
        words.mix_off = base + mix_off_at;
        words.mix_class = base + mix_class_at;
        words.mix_share = base + mix_share_at;
        words.region_soff = base + region_soff_at;
        (words.site_place, words.region_heard) = strand_at.map_or((0, 0), |(p, h)| (base + p, base + h));
        words.site_stretch = stretch_at.map_or(0, |at| base + at);
        (words.mcmap, words.tm) = (base + mcmap_at, mcmap.len() as u64);
        words.skin_entries = skin_entries as u64;
        words.dlist = base + dlist_at;
        words.dstart = base + dstart_at;
        words.olist = base + olist_at;
        words.ostart = base + ostart_at;
        words.status = status.device_ptr();
        words.x = x.device_ptr();
        Ok(Staged { site_pos, region_off, classes, unresolved, definite, echo_has, mix_off, mix_class, mix_share, site_weight, pairs, skin_entries, sites, _tables: tables, status, _x: x })
    }

    /// [realization] **A batch's base** ([`BatchBase`]): the regions staged, the base clock formed
    /// (its paces, skin addresses and frames), the site moments on it, the opening's comparison's forward wherever a read of the batch reads it
    /// (`returning`: the batch's last read returns; a level reads its news in every read), the level's news fetched and its cut staged. The
    /// opening's forward is kept only where the last read compares it (it returns through it before its ticks), and dropped here otherwise.
    pub(crate) fn batch_base(&self, field: &Constitution, regions: &[Region], words: &mut Words, tower: Option<&mut TowerRun<'c>>, returning: bool) -> Result<BatchBase<'c>> {
        if field.scale.is_some() != tower.is_some() {
            return Err(TowerError::Refused("a tower is read with its packets' level"));
        }
        let card = self.card;
        let d = field.declaration;
        let (dw, n, a) = (d.width, d.modes, d.alphabet);
        let m2 = 2 * d.complex();
        let st = self.stage(regions, a, dw, &d, words)?;
        let sites = st.sites;
        // The site moments (§15.1), once for the pass, added into every tick's values.
        let moment = self.timed(Kind::Alloc, || self.take_zeroed::<i64>((sites * m2).max(1))).map_err(device)?;
        words.moment = moment.device_ptr();
        // The turned heads' clocks (§16): their rates, clocks, variations and plainness `[p][t]`, `[p][r]`, and frames.
        let paced = d.paced_heads();
        let kappa = self.timed(Kind::Alloc, || self.take::<i64>((paced * sites).max(1))).map_err(device)?;
        let tau = self.timed(Kind::Alloc, || self.take::<i64>((paced * sites).max(1))).map_err(device)?;
        let sigma = self.timed(Kind::Alloc, || self.take::<i64>((paced * sites).max(1))).map_err(device)?;
        let saddr = self.timed(Kind::Alloc, || self.take::<i64>((3 * paced * n * sites).max(1))).map_err(device)?;
        let plain = self.timed(Kind::Alloc, || self.take::<u8>((paced * regions.len()).max(1))).map_err(device)?;
        let pframe = self.timed(Kind::Alloc, || self.take::<i64>((2 * paced * sites * n).max(1))).map_err(device)?;
        // The clock's skins (`skin_fill`): a word a paced head, support entry and mode at the row's support
        // stride (`E2` entries), and a word a paced head, site, crowd slot and mode; one store for the batch, formed again at each clock.
        let skins = if paced > 0 {
            let pair_words = paced * st.skin_entries * n;
            let crowd_words = paced * sites * words.slots as usize * n;
            Some((self.timed(Kind::Alloc, || self.take::<u32>(pair_words.max(1))).map_err(device)?, self.timed(Kind::Alloc, || self.take::<u32>(crowd_words.max(1))).map_err(device)?))
        } else {
            None
        };
        (words.skin, words.cskin) = skins.as_ref().map_or((0, 0), |(a, b)| (a.device_ptr(), b.device_ptr()));
        // A clock's near phases (two words) and skins (one) a moment mode, site and near offset; one store, formed
        // again for each clock where its moments are read (`clock_fill`).
        let tm = d.moment_modes();
        let clock_store = if paced > 0 && tm > 0 {
            let near = tm * sites * CLOCK_NEAR;
            Some((self.timed(Kind::Alloc, || self.take::<u32>(2 * near)).map_err(device)?, self.timed(Kind::Alloc, || self.take::<u32>(near)).map_err(device)?))
        } else {
            None
        };
        (words.mphase, words.mskin) = clock_store.as_ref().map_or((0, 0), |(a, b)| (a.device_ptr(), b.device_ptr()));
        words.kappa = kappa.device_ptr();
        words.tau = tau.device_ptr();
        words.sigma = sigma.device_ptr();
        words.saddr = saddr.device_ptr();
        words.plain = plain.device_ptr();
        words.pframe = pframe.device_ptr();
        // The base clock's second skin addresses, near and crowd skins and moments, where the rings hold second fades.
        let second_stores = match self.second_fade.get() {
            Some(mut s) => {
                let saddr2 = self.timed(Kind::Alloc, || self.take::<i64>((3 * paced * n * sites).max(1))).map_err(device)?;
                let mskin2 = self.timed(Kind::Alloc, || self.take::<u32>((tm * sites * CLOCK_NEAR).max(1))).map_err(device)?;
                let cskin2 = self.timed(Kind::Alloc, || self.take::<u32>((paced * sites * words.slots as usize * n).max(1))).map_err(device)?;
                let moment2 = self.timed(Kind::Alloc, || self.take_zeroed::<i64>((sites * m2).max(1))).map_err(device)?;
                s.saddr = saddr2.device_ptr();
                s.mskin = if words.mskin != 0 { mskin2.device_ptr() } else { 0 };
                s.cskin = if words.cskin != 0 { cskin2.device_ptr() } else { 0 };
                s.moment = moment2.device_ptr();
                self.second_fade.set(Some(s));
                Some((saddr2, mskin2, cskin2, moment2))
            }
            None => None,
        };
        // [measurement] The batch's clocks' takes.
        self.mark("batch_takes");
        // [the strand's two streams] A batch of passages read by two streams (the stage's `region_heard`).
        let strand = words.region_heard != 0;
        if paced > 0 {
            self.launch("field_paces", ((paced * regions.len()) as u64).clamp(1, 65_535) as u32, PACE_SCAN_THREADS, &mut [arg(words)])?;
            if strand {
                // The open places' clocks: the clock of the known site before each and one bare stride, at every tick.
                self.launch("field_twin_clocks", Self::cells((paced * sites) as u64), THREADS, &mut [arg(words)])?;
            }
            self.launch("field_skin_addresses", Self::cells((paced * n * sites) as u64), THREADS, &mut [arg(words)])?;
            self.launch("field_pframes", Self::cells((paced * sites * n) as u64), THREADS, &mut [arg(words)])?;
        }
        // [P60 item 2] The opening is compared in a training read where the field has the opening's lift: the standing moments' operands are kept.
        let compared = d.opening && returning;
        // A level reads the opening's news in every pass, so the opening's forward runs
        // wherever a level stands; its comparison and return only where the pass returns.
        let opened = d.opening && (returning || field.scale.is_some());
        let kept_moments = self.moments(field, words, regions.len(), sites, opened || strand)?;
        // The second fades' moments on the same clock at the second skins ([`SecondFade`]): their skin addresses, then
        // the moments' own kernels on the second words, kept where the opening or a strand reads their cavity.
        let kept_second = match self.second_words(words) {
            Some(mut w2) => {
                if paced > 0 {
                    self.launch("field_skin_addresses", Self::cells((paced * n * sites) as u64), THREADS, &mut [arg(&mut w2)])?;
                }
                Some(self.moments(field, &w2, regions.len(), sites, opened || strand)?)
            }
            None => None,
        };
        // [the strand's two streams] The open places read the known stream's retarded cavity moments (`field_twin_moment`): the opening's
        // forward formed them where the opening is compared; where it is not, the cavity's forward alone forms them, kept for the reverse.
        let opening = if opened {
            Some(self.opening_forward(field, words, regions, &st, kept_moments, kept_second)?)
        } else {
            if strand {
                let (cmoment, sb, sa) = self.cavity_forward(field, words, regions.len(), sites, kept_moments.as_ref())?;
                let second = match (self.second_words(words), kept_second) {
                    (Some(w2), Some(keep2)) => {
                        let (cmoment, sb, sa) = self.cavity_forward(field, &w2, regions.len(), sites, keep2.as_ref())?;
                        Some(Box::new(StrandBase { keep: keep2, cmoment, sb, sa, second: None }))
                    }
                    _ => None,
                };
                *self.strand_cavity.borrow_mut() = Some(StrandBase { keep: kept_moments, cmoment, sb, sa, second });
            }
            None
        };
        if strand {
            let (mut cp, mut cp2) = match (opening.as_ref(), self.strand_cavity.borrow().as_ref()) {
                (Some(op), _) => (op.cmoment.device_ptr(), op.second.as_ref().map(|s| s.cmoment.device_ptr())),
                (None, Some(c)) => (c.cmoment.device_ptr(), c.second.as_ref().map(|s| s.cmoment.device_ptr())),
                (None, None) => return Err(TowerError::Refused("a strand batch with no cavity moments")),
            };
            self.launch("field_twin_moment", Self::cells((sites * m2) as u64), THREADS, &mut [arg(words), arg(&mut cp)])?;
            // The open places' second moments, the known stream's second cavity moments.
            if let (Some(mut w2), Some(cp2)) = (self.second_words(words), cp2.as_mut()) {
                self.launch("field_twin_moment", Self::cells((sites * m2) as u64), THREADS, &mut [arg(&mut w2), arg(cp2)])?;
            }
        }
        // [G145] The level's news at every place, from the opening's face (`field_level_news`, the host's `Constitution::level_news`), read to the
        // host, which cuts each region's epochs (`level_cut`, a kind of work placed on the host; its bits are the host's own function's).
        // [the record of the two streams §11] A strand's level reads each known site's news and its place's expected news (an open place's
        // news is the expected code of the retarded opening's face of its place), and nothing at the open places, whose own rows of the
        // face are not formed (`field_level_news_strand`, the host's `Constitution::strand_news`).
        let strand_level = tower.as_ref().is_some_and(|tr| tr.before.is_some());
        let (news, open_news) = match (opening.as_ref(), field.scale.is_some()) {
            (Some(op), true) if strand_level => {
                let out = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                let expected = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                let (mut mp, mut tp, mut np, mut ep) = (op.masses.device_ptr(), op.totals.device_ptr(), out.device_ptr(), expected.device_ptr());
                self.launch("field_level_news_strand", Self::warps(sites as u64), THREADS, &mut [arg(words), arg(&mut mp), arg(&mut tp), arg(&mut np), arg(&mut ep)])?;
                (Some(self.timed(Kind::Copy, || card.fetch_range(&out, 0, sites)).map_err(device)?), Some(self.timed(Kind::Copy, || card.fetch_range(&expected, 0, sites)).map_err(device)?))
            }
            (Some(op), true) => {
                let out = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                let (mut mp, mut tp, mut np) = (op.masses.device_ptr(), op.totals.device_ptr(), out.device_ptr());
                self.launch("field_level_news", Self::warps(sites as u64), THREADS, &mut [arg(words), arg(&mut mp), arg(&mut tp), arg(&mut np)])?;
                (Some(self.timed(Kind::Copy, || card.fetch_range(&out, 0, sites)).map_err(device)?), None)
            }
            _ => (None, None),
        };
        // Her face's expectation of the level's rise store's mean news at every place, where the
        // store is charged (`field_level_rise_expect`, the host's `rise_expect`), read to the host, which names the store's ends in time.
        let charged = field.scale.as_deref().and_then(|s| s.units.as_ref()).filter(|u| u.charged());
        let expect: Option<Vec<(i128, i128)>> = match (opening.as_ref(), charged) {
            (Some(op), Some(u)) if news.is_some() => {
                let table = u.rise_table(field.declaration.alphabet);
                let tb = self.timed(Kind::Copy, || card.upload(&table)).map_err(device)?;
                let num = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
                let den = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
                let (mut mp, mut tp, mut np, mut dp) = (op.masses.device_ptr(), tb.device_ptr(), num.device_ptr(), den.device_ptr());
                self.launch("field_level_rise_expect", Self::warps(sites as u64), THREADS, &mut [arg(words), arg(&mut mp), arg(&mut tp), arg(&mut np), arg(&mut dp)])?;
                let n = self.timed(Kind::Copy, || card.fetch_range(&num, 0, sites)).map_err(device)?;
                let d = self.timed(Kind::Copy, || card.fetch_range(&den, 0, sites)).map_err(device)?;
                Some(n.into_iter().zip(d).collect())
            }
            _ => None,
        };
        // The opening's forward ends here where no read compares it (a strand batch keeps the cavity's part of it for its reverse or its ticks).
        let opening = match opening {
            Some(op) if !compared && strand => {
                let Opening { keep, cmoment, sb, sa, second, .. } = op;
                *self.strand_cavity.borrow_mut() = Some(StrandBase { keep, cmoment, sb, sa, second });
                None
            }
            other => other.filter(|_| compared),
        };
        let tb = match tower {
            Some(tr) => Some(self.tower_batch(field, tr, &st, regions.len(), news.as_deref().ok_or(TowerError::Refused("a level without the opening's news"))?, open_news.as_deref(), expect.as_deref())?),
            None => None,
        };
        self.mark("batch_base");
        Ok(BatchBase { st, kappa, tau, sigma, saddr, plain, pframe, moment, _skins: skins, _clock_store: clock_store, _second: second_stores, opening, early: None, tb, reads: 0 })
    }

    /// One read of a batch of regions on its base ([`Resident::batch_base`]): the opening and the forward, each unresolved site's face (and its
    /// logits when `logits`), when `g` is given the reverse added into it, and with `keep` the still heads' last-tick weight rows of those sites
    /// (the batch's one region). With `first` (a field that reads twice, [`Declaration::mark`]) it is the batch's first read: the forward to
    /// the faces with no reading, its return added into `g` where given ([G180] both reads are compared), and each silent site's shares of its
    /// face left on the card in `first`, nothing fetched.
    #[allow(clippy::type_complexity)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn batch(&self, field: &Constitution, regions: &[Region], at_region: usize, words: &mut Words, base: &mut BatchBase<'c>, g: Option<&CardBuffer<'c, i128>>, logits: bool, keep: Option<&[usize]>, mut tower: Option<&mut TowerRun<'c>>, first: Option<&mut Option<Pooled<'c, u32>>>) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Option<Vec<i64>>>>, Rows, Vec<Vec<u64>>)> {
        if field.scale.is_some() != tower.is_some() || field.scale.is_some() != base.tb.is_some() {
            return Err(TowerError::Refused("a tower is read with its packets' level"));
        }
        // [the ring record §4] A first read is the built read: no logits, no kept rows, no mark of its own, and none of the readings below (they
        // read the second read, the field's). [definition] Where the pass returns, the first read returns too,
        // into the same covector: both reads are compared (the host's `Constitution::returned` with `Forward::first`), and the run halves the sum once.
        let reading = first.is_none();
        if !reading && (logits || keep.is_some() || words.mark_share != 0) {
            return Err(TowerError::Refused("a field's first read with a reading or a mark"));
        }
        let card = self.card;
        let d = field.declaration;
        let (dw, m, n, a, heads) = (d.width, d.complex(), d.modes, d.alphabet, d.heads);
        let m2 = 2 * m;
        let st = &base.st;
        let (sites, pairs) = (st.sites, st.pairs);
        let (site_pos, region_off, classes, unresolved) = (&st.site_pos, &st.region_off, &st.classes, &st.unresolved);
        let (echo_has, mix_off, mix_class, mix_share, site_weight) = (&st.echo_has, &st.mix_off, &st.mix_class, &st.mix_share, &st.site_weight);
        let status = &st.status;
        let returning = g.is_some();
        // The shares are stored for a return's reverse, for the rows `keep` reads, and for a logits read's
        // echo (§15.3: the round trips of consecutive ticks, so every tick is kept).
        let stored = returning || keep.is_some() || logits;
        let kept = returning || logits;
        // The pairs' block `e` is read past its rows' supports only by a logits read (the echo's round trips at the reverse
        // pair, the held rows and the rows' currents over every entry of a row) and by a landmark read (whole rows fetched): only those take it zeroed.
        let dense = logits || keep.is_some();
        // The read before's level ticks end before this read's are taken.
        if let Some(tb) = base.tb.as_mut() {
            tb.ticks = Vec::new();
        }
        // A field with heard rows stores its heard tick's shares in every forward, so its ticks hold the crowds' shares too.
        let ticks: Vec<Tick> = (0..if kept { d.ticks } else { 1 }).map(|_| self.tick(sites, pairs, regions.len(), field, stored || field.heard.is_some(), returning, dense)).collect::<Result<_>>()?;
        // The round trips a site's echo sums (128 bits a site), over the heads and the ticks.
        let trips = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(sites.max(1))).map_err(device)?;
        words.trips = trips.device_ptr();
        // Every receiver's probe chart of the read, once a tick (§16.19), framed and put at unit power by head.
        let pr = self.timed(Kind::Alloc, || self.take::<i64>((sites * m2).max(1))).map_err(device)?;
        words.pr = pr.device_ptr();
        let paced = d.paced_heads();
        // [§16.44] The base clock (the batch's, [`BatchBase`]): the words hold it from here to the first tick's end, and again after the ticks.
        let base_clock = base.clock();
        set_clock(words, None, base_clock);
        let t64 = sites as u64;
        // [measurement] The read's ticks' takes.
        self.mark("batch_takes");
        self.launch("field_open", Self::cells(t64 * dw as u64), THREADS, &mut [arg(words)])?;
        // [realization] A read after the first forms the base clock's phases and skins again (`clock_fill`, as the base's
        // moments did): the first read's blanks formed their own clocks' in the same stores, and the crowds and the moments read the clock's.
        if base.reads > 0 {
            self.clock_fill(field, words, sites)?;
        }
        base.reads += 1;
        // The moment's chart into the face (§16.22, the host's `Constitution::open`): `x⁰ += release(C s + b, 24)`.
        let (mface, mface_bias, rmface) = moment_face(field);
        self.affine("field_affine_x64", words, mface, mface_bias, rmface, dw, m2, words.moment, m2, 0, dw, words.x, false)?;
        // The second fades' chart into the face (the host's `Constitution::twin_term`): `x⁰ += release(C′ s′, 24)`, no bias.
        if let Some(s2) = self.second_fade.get() {
            let (tface, rtface) = twin_face(field);
            self.affine("field_affine_x64", words, tface, u64::MAX, rtface, dw, m2, s2.moment, m2, 0, dw, words.x, false)?;
        }
        // [realization] **The ring written into the medium** (the host's
        // `RingRows::scan_written`): each strand region's open sites' openings fetched, the ring's scan on the host (the regions in parallel,
        // the rows read once), and each source added into the medium at its known and open sites before the ticks, so every tick reads it.
        *self.ring_written.borrow_mut() = None;
        if let Some(rg) = field.ring.as_ref().filter(|r| r.writes()) {
            let heard_n: Vec<u32> = self.strand_heard.borrow().clone();
            if !heard_n.is_empty() && heard_n.len() == regions.len() {
                use rayon::prelude::*;
                let mut xs = self.timed(Kind::Copy, || card.fetch_range(&st._x, 0, sites * dw)).map_err(device)?;
                let rd = rg.read(field.exponential());
                let xs_ro = &xs;
                let written: Vec<Option<(usize, usize, usize, Vec<usize>, holonics_engine::field::ring::Written)>> = regions
                    .par_iter()
                    .enumerate()
                    .map(|(r, region)| -> Result<Option<(usize, usize, usize, Vec<usize>, holonics_engine::field::ring::Written)>> {
                        let first = region_off[r] as usize;
                        let len = region.classes.len();
                        let n = (heard_n[r] as usize).min(len);
                        if n == 0 || 2 * n != len {
                            return Ok(None);
                        }
                        let cls: Vec<usize> = region.classes[..n].to_vec();
                        let x0: Vec<Vec<i64>> = (0..n).map(|i| xs_ro[(first + n + i) * dw..(first + n + i + 1) * dw].to_vec()).collect();
                        let w = rg.scan_written(field.exponential(), &rd, &cls, &x0, d.lanes)?;
                        Ok(Some((r, first, n, cls, w)))
                    })
                    .collect::<Result<_>>()?;
                let written: Vec<_> = written.into_iter().flatten().collect();
                for (_, first, n, _, w) in &written {
                    for t in 0..*n {
                        for (site, src) in [(first + t, &w.known[t]), (first + n + t, &w.open[t])] {
                            if let Some(v) = src {
                                xs[site * dw..(site + 1) * dw].iter_mut().zip(v).for_each(|(a, b)| *a += b);
                            }
                        }
                    }
                }
                self.timed(Kind::Copy, || card.write(&st._x, 0, &xs)).map_err(device)?;
                *self.ring_written.borrow_mut() = Some(written);
                self.mark("ring_written");
            }
        }
        // [realization] **The opening's return runs at the end of its own forward, before the ticks.** It reads only its
        // forward's buffers, the constitution, the base clock's frames and clocks (the words hold the base clock here and again at the reverse's start,
        // and its kernels read no filled clock store) and the stage's host arrays; it adds into `g` and into the base clock's two covectors, taken here
        // zeroed and handed to the reverse as its own, every one an integer sum, so the order is the realization's. Its forward's buffers end here,
        // so none stands beside the ticks, the face or the reverse: held across them they added a buffer to each class they share, and the card's pool
        // passed its budget by about a tenth of a gigabyte, freeing and allocating again at three take sites every section (G143's profiled logs).
        // [realization] The forward is the base's (formed once a batch), and the first read that returns takes it.
        // [G180] Where the field reads twice both reads return, and the opening's comparison gives each the same bits (it reads the base clock and
        // the cavity openings, no read's own state, as the host's `opening_compare_return` reads `pass.paces`): the first read returns it once into
        // its own buffer, takes that twice into `g` (`field_wide_add`), and leaves a copy of the base clock's covectors it gave for the second
        // read (`BatchBase::early`), so the forward still ends before the first read's ticks.
        let early_clocks = match base.opening.take() {
            Some(op) if !returning => {
                // A read that does not return leaves the forward to the read that does.
                base.opening = Some(op);
                None
            }
            Some(op) => {
                // [P60 item 1d] The opening's code at every compared place, where the training path reads it: each place's mass at its class and its total.
                if self.opening_wanted.get() {
                    let picked = self.timed(Kind::Alloc, || self.take::<u64>(sites.max(1))).map_err(device)?;
                    let mut cw = *words;
                    cw.unresolved = op.compare.device_ptr();
                    let (mut mp, mut pp) = (op.masses.device_ptr(), picked.device_ptr());
                    self.launch("field_face_at_class", Self::cells(sites as u64), THREADS, &mut [arg(&mut cw), arg(&mut mp), arg(&mut pp)])?;
                    let picked = self.timed(Kind::Copy, || card.fetch_range(&picked, 0, sites)).map_err(device)?;
                    let totals = self.timed(Kind::Copy, || card.fetch_range(&op.totals, 0, sites)).map_err(device)?;
                    let mask = self.timed(Kind::Copy, || card.fetch_range(&op.compare, 0, sites)).map_err(device)?;
                    let mut out = self.opening_out.borrow_mut();
                    for r in 0..regions.len() {
                        let span = region_off[r] as usize..region_off[r + 1] as usize;
                        out.push(span.map(|t| (mask[t] != 0).then(|| TowerFace { masses: vec![u128::from(picked[t])], total: totals[t] as u128 }.code(0))).collect());
                    }
                }
                let g = g.ok_or(TowerError::Refused("the opening is compared only where the pass returns"))?;
                let gtau = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((paced * sites).max(1))).map_err(device)?;
                let gsig = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((paced * sites).max(1))).map_err(device)?;
                (words.gtau, words.gsig) = (gtau.device_ptr(), gsig.device_ptr());
                let tables = (classes.as_slice(), unresolved.as_slice(), site_pos.as_slice(), mix_off.as_slice(), mix_class.as_slice(), mix_share.as_slice());
                if reading {
                    self.opening_back(field, words, &op, g, tables, sites)?;
                } else {
                    let len = field.layout().len;
                    let once = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(len)).map_err(device)?;
                    self.opening_back(field, words, &op, &once, tables, sites)?;
                    let (mut gp, mut op1, mut count, mut times) = (g.device_ptr(), once.device_ptr(), len as u64, 2u32);
                    self.launch("field_wide_add", Self::cells(len as u64), THREADS, &mut [arg(&mut gp), arg(&mut op1), arg(&mut count), arg(&mut times)])?;
                    let words128 = (paced * sites).max(1);
                    let (tau2, sig2) = (self.timed(Kind::Alloc, || self.take::<i128>(words128)).map_err(device)?, self.timed(Kind::Alloc, || self.take::<i128>(words128)).map_err(device)?);
                    let stream = card.stream();
                    stream.copy_device_to_device_async(tau2.device_ptr(), gtau.device_ptr(), 16 * words128).map_err(|e| device(e.into()))?;
                    stream.copy_device_to_device_async(sig2.device_ptr(), gsig.device_ptr(), 16 * words128).map_err(|e| device(e.into()))?;
                    base.early = Some((tau2, sig2));
                }
                // [the strand's two streams] The cavity's part of the opening's forward stays for the open places' return.
                if words.region_heard != 0 {
                    let Opening { keep, cmoment, sb, sa, second, .. } = op;
                    *self.strand_cavity.borrow_mut() = Some(StrandBase { keep, cmoment, sb, sa, second });
                } else {
                    drop(op);
                }
                Some((gtau, gsig))
            }
            // [G180] The second read's base clock covectors from the opening's comparison, as the first read's gave them.
            None => base.early.take(),
        };
        // The level's ticks, the read's own.
        if let Some(tb) = base.tb.as_mut() {
            tb.ticks = self.level_ticks(field, tb, regions.len(), stored, returning, kept)?;
        }
        let tb = base.tb.as_ref();
        self.mark("batch_setup");
        // [§16.44] The blanks run at the bare rate in the first tick, and each later tick at the faces the tick before
        // gave them (the host's `pass`).
        // [the strand's two streams] An open place of a strand runs on the bare clock at every tick: no clock is read again there.
        let blanks = paced > 0 && words.region_heard == 0 && (0..sites).any(|t| unresolved[t] != 0 && st.mix_off[t] == st.mix_off[t + 1]);
        let mut clocks: Vec<Option<CardClock<'c>>> = vec![None];
        // [measurement; part P2] The carry circles' gates, where read: one accumulator a batch, added into after each tick's forward from that tick's
        // own gate and leak reads, fetched once the ticks end.
        // The heard shares as a second face (`HeardJoin::Shares`): its card half joins
        // her face after `field_face` and returns from her own (`field_heard_join`, `field_heard_second`). A loud face under it, and a level's
        // join or a unit bank on a field that holds it, have no card realization (the host refuses the second where it meets them).
        let shares_joined = field.heard.as_ref().is_some_and(|hr| matches!(hr.join, holonics_engine::field::heard::HeardJoin::Shares | holonics_engine::field::heard::HeardJoin::Fovea));
        if shares_joined && field.declaration.loud {
            return Err(TowerError::Refused("the heard shares' second face under a loud face has no card realization"));
        }
        // The heard rows' bins, `[t][A]` (`field_heard_bins`), where the field holds heard rows and the batch is a
        // passage read by two streams (`Resident::strand_heard`): the host reads the heard rows in the strand's pass alone
        // (`Constitution::strand_pass`), so a region of the law's batch (a prose region's open places at their domain's weight) meets none.
        let strand_batch = {
            let h = self.strand_heard.borrow();
            !h.is_empty() && h.len() == regions.len()
        };
        let heard_bins = if field.heard.is_some() && strand_batch { Some(self.timed(Kind::Alloc, || self.take_zeroed::<u64>((sites * a).max(1))).map_err(device)?) } else { None };
        // The woven strings (`HeardRows::weave`): each string's row `[k][t][A]` at its own tick and head (the block's
        // own first), and the strings' grips, where the block weaves; the joint is formed into `heard_bins` once the ticks end.
        let woven: Option<(Pooled<'c, u64>, CardBuffer<'c, i32>, Vec<(usize, usize)>)> = match (field.heard.as_ref().filter(|hr| !hr.weave.is_empty()), heard_bins.as_ref()) {
            (Some(hr), Some(_)) => {
                let strings = hr.strings();
                let rows = self.timed(Kind::Alloc, || self.take_zeroed::<u64>((strings.len() * sites * a).max(1))).map_err(device)?;
                let grips = self.card.upload(hr.grips(dw)).map_err(device)?;
                Some((rows, grips, strings))
            }
            _ => None,
        };
        let gate_acc = if reading && d.carry > 0 && self.carry_gates.borrow().is_some() { Some(self.timed(Kind::Alloc, || self.take_zeroed::<u64>(2 * d.carry + 1)).map_err(device)?) } else { None };
        // The chart's facets drive the circles they read: their operands go up before the ticks run, with the drive's
        // return's sums at zero.
        let facet_bufs = match (field.chart.as_ref(), strand_batch) {
            (Some(c), true) => {
                let chi = self.card.upload(&c.chi).map_err(device)?;
                let cw = self.card.upload(&c.w).map_err(device)?;
                let dwd = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(c.w.len().max(1))).map_err(device)?;
                let dchid = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(c.chi.len().max(1))).map_err(device)?;
                let balance = if c.balanced() { Some((self.card.upload(&c.periods).map_err(device)?, self.card.upload(&c.bal).map_err(device)?)) } else { None };
                let (periods, cb) = balance.as_ref().map_or((0, 0), |(p, b)| (p.device_ptr(), b.device_ptr()));
                *self.facet.borrow_mut() = Some(FacetCard { chi: chi.device_ptr(), w: cw.device_ptr(), periods, cb, b: c.circles as u32, j: c.width as u32, last: if kept { d.ticks - 1 } else { 0 }, g: 0, dw: dwd.device_ptr(), dchi: dchid.device_ptr() });
                Some((chi, cw, dwd, dchid, balance))
            }
            _ => {
                *self.facet.borrow_mut() = None;
                None
            }
        };
        for k in 0..d.ticks {
            set_clock(words, clocks[k].as_ref(), base_clock);
            if let (Some(tr), Some(tb)) = (tower.as_deref_mut(), tb) {
                if k == tr.split {
                    self.tower_forward(field, words, tr, tb, regions.len(), stored, returning, kept)?;
                    // The level's face, on the host beside the card, on the read the forward formed.
                    self.unit_face_host(field, tr, tb)?;
                }
            }
            self.tick.set(Some(k as u32));
            self.tick_forward(field, words, &ticks, k, kept, stored, keep.is_some(), logits, returning, pr.device_ptr(), sites, pairs, regions.len())?;
            self.tick.set(None);
            // [definition] The heard rows' bins (`Constitution::heard`): each open place's share a symbol over the
            // heard head's row at the heard tick, while that tick's pair block stands.
            if let (Some(hr), Some(bins), None) = (field.heard.as_ref().filter(|hr| hr.tick == k && hr.join != holonics_engine::field::heard::HeardJoin::Fovea), heard_bins.as_ref(), woven.as_ref()) {
                let tick = &ticks[if kept { k } else { 0 }];
                let (mut ep, mut hh, mut bp) = (tick.e.device_ptr(), hr.head as u32, bins.device_ptr());
                self.launch("field_heard_bins", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut ep), arg(&mut hh), arg(&mut bp)])?;
            }
            // Each woven string at its own tick, into its own row.
            if let Some((rows, _, strings)) = woven.as_ref() {
                for (j, &(_, hk)) in strings.iter().enumerate().filter(|&(_, &(tk, _))| tk == k) {
                    let tick = &ticks[if kept { k } else { 0 }];
                    let (mut ep, mut hh, mut bp) = (tick.e.device_ptr(), hk as u32, rows.device_ptr() + (j * sites * a * std::mem::size_of::<u64>()) as u64);
                    self.launch("field_heard_bins", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut ep), arg(&mut hh), arg(&mut bp)])?;
                }
            }
            if let Some(acc) = gate_acc.as_ref() {
                let tick = &ticks[if kept { k } else { 0 }];
                (words.pg, words.pgam) = (tick.pg.device_ptr(), tick.pgam.device_ptr());
                let mut ap = acc.device_ptr();
                self.launch("field_carry_gates_read", Self::cells((sites * d.carry) as u64), THREADS, &mut [arg(words), arg(&mut ap)])?;
            }
            if k + 1 < d.ticks {
                let next = if blanks { Some(self.blank_clock(field, words, regions.len(), sites)?) } else { None };
                clocks.push(next);
            }
        }
        set_clock(words, None, base_clock);
        if let Some(acc) = gate_acc.as_ref() {
            let read = self.timed(Kind::Copy, || card.fetch(&**acc)).map_err(device)?;
            if let Some(sum) = self.carry_gates.borrow_mut().as_mut() {
                for (s, &v) in sum.iter_mut().zip(&read) {
                    *s += u128::from(v);
                }
            }
        }
        // Each named site's clocks by tick (a reading, §16.44), the batch's one region.
        if let Some(named) = self.clock_sites.borrow().as_ref().filter(|_| reading) {
            let mut out = self.clock_out.borrow_mut();
            for &i in named {
                if regions.len() != 1 || i >= sites {
                    return Err(TowerError::Refused("a clock's site outside its region"));
                }
                let mut read = BlankClocks::default();
                for clock in &clocks {
                    read.ticks.push(match clock {
                        Some(c) if unresolved[i] != 0 && st.mix_off[i] == st.mix_off[i + 1] => {
                            let kappa = self.timed(Kind::Copy, || card.fetch_range(&c.kappa, 0, paced * sites)).map_err(device)?;
                            let masses = self.timed(Kind::Copy, || card.fetch_range(&c.masses, i * a, a)).map_err(device)?;
                            let total = self.timed(Kind::Copy, || card.fetch_range(&c.totals, i, 1)).map_err(device)?;
                            Some(((0..paced).map(|p| kappa[p * sites + i]).collect(), TowerFace { masses: masses.into_iter().map(|m| m as u128).collect(), total: total[0] as u128 }))
                        }
                        _ => None,
                    });
                }
                out.push(read);
            }
        }
        // [measurement] The charts by stage, where they are read: each tick's chart at its opening,
        // gathered at the open sites (`field_gather_rows32`), and after the last tick the face's (below).
        let open_at: Vec<u32> = (0..sites as u32).filter(|&t| unresolved[t as usize] != 0).collect();
        let mut stage_rows: Option<Vec<Vec<i32>>> = None;
        let gather = |src: u64, at: &CardBuffer<'c, u32>| -> Result<Vec<i32>> {
            let rows = self.timed(Kind::Alloc, || self.take::<i32>((open_at.len() * dw).max(1))).map_err(device)?;
            let (mut sp, mut ap, mut count, mut width, mut dp) = (src, at.device_ptr(), open_at.len() as u64, dw as u32, rows.device_ptr());
            self.launch("field_gather_rows32", Self::cells((open_at.len() * dw) as u64), THREADS, &mut [arg(&mut sp), arg(&mut ap), arg(&mut count), arg(&mut width), arg(&mut dp)])?;
            self.timed(Kind::Copy, || card.fetch_range(&rows, 0, open_at.len() * dw)).map_err(device)
        };
        let (charted, paired) = (self.tick_charts.borrow().is_some(), self.tick_pairs.borrow().is_some());
        let open_buf = if reading && (charted || paired) && !open_at.is_empty() { Some(self.timed(Kind::Copy, || self.take_up(&open_at)).map_err(device)?) } else { None };
        let mut pair_rows: Option<Vec<Vec<i32>>> = None;
        if let Some(at) = open_buf.as_ref() {
            if charted {
                let mut stages = Vec::with_capacity(ticks.len() + 1);
                for tick in &ticks {
                    stages.push(gather(tick.read.device_ptr(), at)?);
                }
                stage_rows = Some(stages);
            }
            // (each tick's pair chart `r̂′`, what the tick's pairs read, where her tension is read)
            if paired {
                pair_rows = Some(ticks.iter().map(|tick| gather(tick.read2.device_ptr(), at)).collect::<Result<_>>()?);
            }
        }
        // (and at the known sites, where they are read: each tick's whole `r̂′` fetched, the known sites kept below)
        let known_rows: Option<Vec<Vec<i32>>> = if reading && self.known_pairs.borrow().is_some() {
            Some(ticks.iter().map(|tick| self.timed(Kind::Copy, || card.fetch_range(&tick.read2, 0, sites * dw)).map_err(device)).collect::<Result<_>>()?)
        } else {
            None
        };
        // [measurement] The lanes' scales by stage, where they are read: each tick's at its opening (below),
        // and after the last tick the face's (the stage the faces read). Every site's scales are fetched and the open sites' kept.
        let mut stage_scales: Option<Vec<Vec<i128>>> = None;
        if reading && self.tick_scales.borrow().is_some() {
            let lanes = field.declaration.lanes;
            let mut stages = Vec::with_capacity(ticks.len() + 1);
            for tick in &ticks {
                stages.push(self.timed(Kind::Copy, || card.fetch_range(&tick.scale, 0, sites * lanes)).map_err(device)?);
            }
            stage_scales = Some(stages);
        }
        // Each tick's reads, where the ticks are read (a reading of expansion and volume).
        if let Some(out) = self.tick_reads.borrow_mut().as_mut().filter(|_| reading) {
            let mut per: Vec<Vec<TickRead>> = vec![Vec::new(); regions.len()];
            for tick in &ticks {
                let read = self.timed(Kind::Copy, || card.fetch_range(&tick.read, 0, sites * dw)).map_err(device)?;
                let lanes = field.declaration.lanes;
                let scale = self.timed(Kind::Copy, || card.fetch_range(&tick.scale, 0, sites * lanes)).map_err(device)?;
                let read2 = self.timed(Kind::Copy, || card.fetch_range(&tick.read2, 0, sites * dw)).map_err(device)?;
                let scale2 = self.timed(Kind::Copy, || card.fetch_range(&tick.scale2, 0, sites * lanes)).map_err(device)?;
                for (r, slot) in per.iter_mut().enumerate() {
                    let (a0, a1) = (region_off[r] as usize, region_off[r + 1] as usize);
                    slot.push(TickRead {
                        read: read[a0 * dw..a1 * dw].to_vec(),
                        scale: scale[a0 * lanes..a1 * lanes].to_vec(),
                        pair_read: read2[a0 * dw..a1 * dw].to_vec(),
                        pair_scale: scale2[a0 * lanes..a1 * lanes].to_vec(),
                    });
                }
            }
            out.extend(per);
        }
        // Each named site's near field by offset (a reading, §16.42): every kept tick's shares of each head, the batch's one
        // region.
        if let Some(named) = self.near_sites.borrow().as_ref().filter(|_| reading) {
            let mut out = self.near_out.borrow_mut();
            for &i in named {
                if regions.len() != 1 || i >= sites {
                    return Err(TowerError::Refused("a near-field site outside its region"));
                }
                let mut near = NearOffsets::default();
                for tick in &ticks {
                    for h in 0..heads {
                        let row = self.timed(Kind::Copy, || card.fetch_range(&tick.e, h * pairs + i * sites, sites)).map_err(device)?;
                        let (mut before, mut after) = ([0u64; NEAR - 1], [0u64; NEAR - 1]);
                        for (d, (b, a)) in before.iter_mut().zip(after.iter_mut()).enumerate() {
                            if let Some(&e) = i.checked_sub(d + 1).and_then(|j| row.get(j)) {
                                *b = e;
                            }
                            if let Some(&e) = row.get(i + d + 1) {
                                *a = e;
                            }
                        }
                        near.before.push(before);
                        near.after.push(after);
                    }
                }
                out.push(near);
            }
        }
        // A held read's rows by where their mass lies (a reading for the receipts): each kept tick's shares.
        if let Some(questions) = self.held_questions.borrow().as_ref().filter(|_| reading) {
            let starts: Vec<u32> = (0..regions.len()).map(|r| questions[at_region + r] as u32).collect();
            let starts_c = self.timed(Kind::Copy, || self.take_up(&starts)).map_err(device)?;
            let acc = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(d.ticks * heads * 9)).map_err(device)?;
            for (k, tick) in ticks.iter().enumerate() {
                set_tick(words, tick, returning);
                set_clock(words, clocks.get(k).and_then(Option::as_ref).filter(|_| kept), base_clock);
                let (mut sp, mut tk, mut ap) = (starts_c.device_ptr(), k as u32, acc.device_ptr());
                self.launch("field_held_rows", Self::warps((heads * sites) as u64), THREADS, &mut [arg(words), arg(&mut sp), arg(&mut tk), arg(&mut ap)])?;
            }
            let cells = self.timed(Kind::Copy, || self.card.fetch_range(&*acc, 0, d.ticks * heads * 9)).map_err(device)?;
            let mut total = self.held_cells.borrow_mut();
            if total.is_empty() {
                total.resize(cells.len(), 0);
            }
            for (t, c) in total.iter_mut().zip(cells) {
                *t += c;
            }
        }
        // The held rows' currents by where they come from (a reading, §16.21): each kept tick's shares.
        if let Some(questions) = self.row_questions.borrow().as_ref().filter(|_| reading) {
            let span = 2 * n;
            let starts: Vec<u32> = (0..regions.len()).map(|r| questions[at_region + r] as u32).collect();
            let starts_c = self.timed(Kind::Copy, || self.take_up(&starts)).map_err(device)?;
            for (k, tick) in ticks.iter().enumerate() {
                set_tick(words, tick, returning);
                set_clock(words, clocks.get(k).and_then(Option::as_ref).filter(|_| kept), base_clock);
                let far = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(heads * sites * span)).map_err(device)?;
                let near = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(heads * sites * span)).map_err(device)?;
                let rest = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(heads * sites * span)).map_err(device)?;
                let top = self.timed(Kind::Alloc, || self.take_zeroed::<u64>(heads * sites)).map_err(device)?;
                let (mut sp, mut fp, mut np, mut rp, mut tp) = (starts_c.device_ptr(), far.device_ptr(), near.device_ptr(), rest.device_ptr(), top.device_ptr());
                self.launch("field_row_currents", Self::warps((heads * sites) as u64), THREADS, &mut [arg(words), arg(&mut sp), arg(&mut fp), arg(&mut np), arg(&mut rp), arg(&mut tp)])?;
                let (fv, nv) = (self.card.fetch_range(&*far, 0, heads * sites * span).map_err(device)?, self.card.fetch_range(&*near, 0, heads * sites * span).map_err(device)?);
                let rv = self.card.fetch_range(&*rest, 0, heads * sites * span).map_err(device)?;
                let tv = self.card.fetch_range(&*top, 0, heads * sites).map_err(device)?;
                let mut out = self.row_out.borrow_mut();
                for (r, region) in regions.iter().enumerate() {
                    let first = region_off[r] as usize;
                    for h in 0..heads {
                        for t in (0..region.classes.len()).filter(|&t| region.unresolved[t]) {
                            let at = (h * sites + first + t) * span;
                            out[at_region + r].push(RowCurrent { tick: k as u32, head: h as u32, site: t as u32, far: fv[at..at + span].to_vec(), near: nv[at..at + span].to_vec(), rest: rv[at..at + span].to_vec(), top: tv[h * sites + first + t], covector: Vec::new() });
                        }
                    }
                }
            }
        }
        set_clock(words, None, base_clock);
        // The faces at the unresolved sites.
        let fread = self.timed(Kind::Alloc, || self.take::<i32>(sites * dw)).map_err(device)?;
        // [realization] The face's scale and totals, and the lift below, are taken without zeroing: each word
        // read is written first, at the open sites (`unresolved`) alone. `field_chart` writes every lane's scale of an open site, and its one reader,
        // `field_ratio_adjoint` (the reverse's, on the same sites), reads the scale only there. `field_face` writes an open site's total, and its
        // readers read it only there: `field_face_covector`, the host's faces at the batch's end and a port's places (`unresolved[t] != 0`).
        let fscale = self.timed(Kind::Alloc, || self.take::<i128>(sites * field.declaration.lanes)).map_err(device)?;
        let z = self.timed(Kind::Alloc, || self.take::<i64>(sites * a)).map_err(device)?;
        let masses = self.timed(Kind::Alloc, || self.take::<u64>(sites * a)).map_err(device)?;
        let totals = self.timed(Kind::Alloc, || self.take::<i128>(sites)).map_err(device)?;
        self.chart(words, words.x, &fread, &fscale, true)?;
        if let Some(stages) = stage_scales.as_mut() {
            stages.push(self.timed(Kind::Copy, || card.fetch_range(&fscale, 0, sites * field.declaration.lanes)).map_err(device)?);
        }
        // [P57 item 2] The chart after the last tick, the stage the faces read, gathered at the open sites beside each tick's.
        if let (Some(stages), Some(at)) = (stage_rows.as_mut(), open_buf.as_ref()) {
            stages.push(gather(fread.device_ptr(), at)?);
        }
        // The face read through the encoding (§16.26, the host's `Constitution::tied`): the lift `y = R r̂ + b_R`, then
        // `z(a) = rel(⟨E(a), y⟩, 16) + c_a`. [P58 item 2] The lift unzeroed: `affine` writes an open site's every output, and its readers,
        // `field_tied_face` and the reverse's `field_tied_back_e`, read it at open sites alone.
        let lift = self.timed(Kind::Alloc, || self.take::<i64>(sites * dw)).map_err(device)?;
        let lift_bias = field.layout().lift_bias as u64;
        self.affine("field_affine_x32", words, words.read, lift_bias, words.rread, dw, dw, fread.device_ptr(), dw, lift.device_ptr(), dw, 0, true)?;
        // [definition] The heard rows in the lift (`Constitution::heard`): each open place's gate from its read, then
        // its bins' encodings gated into the lift before the tied face reads it. The gate stays for the reverse.
        // The woven joint into the row the second face reads (`field_heard_woven`).
        if let (Some((rows, grips, strings)), Some(bins)) = (woven.as_ref(), heard_bins.as_ref()) {
            let (mut rp, mut kk, mut gp, mut bp) = (rows.device_ptr(), strings.len() as u32, grips.device_ptr(), bins.device_ptr());
            self.launch("field_heard_woven", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut kk), arg(&mut gp), arg(&mut bp)])?;
        }
        let heard_gate = match (field.heard.as_ref(), heard_bins.as_ref()) {
            (Some(hr), Some(bins)) => {
                let gate = self.card.upload(&hr.gate).map_err(device)?;
                let gt = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                let (mut gp, mut rp, mut tp) = (gate.device_ptr(), fread.device_ptr(), gt.device_ptr());
                self.launch("field_heard_gate", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut gp), arg(&mut rp), arg(&mut tp)])?;
                // the rows in the lift; under the second face the lift is hers and the shares join her face below
                if hr.join == holonics_engine::field::heard::HeardJoin::Rows {
                    let (mut bp, mut tp, mut enc, mut yp) = (bins.device_ptr(), gt.device_ptr(), words.enc, lift.device_ptr());
                    self.launch("field_heard_lift", Self::cells(t64 * dw as u64), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut tp), arg(&mut enc), arg(&mut yp)])?;
                }
                Some((gate, gt))
            }
            _ => None,
        };
        // Where the face reads its sites' loudness (the host's `Constitution::loud_beta` and `Constitution::tied_sharp`): each open
        // site's sharpness from the face's lanes' powers, then the face at it, the plain face kept for the return.
        let loud = if field.declaration.loud {
            let lanes = field.declaration.lanes;
            let beta = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
            let lambda = self.timed(Kind::Alloc, || self.take::<i64>((sites * lanes).max(1))).map_err(device)?;
            let plain = self.timed(Kind::Alloc, || self.take::<i64>((sites * a).max(1))).map_err(device)?;
            let (mut sp, mut at, mut bp, mut lp) = (fscale.device_ptr(), field.layout().loud as u64, beta.device_ptr(), lambda.device_ptr());
            self.launch("field_loud_beta", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut sp), arg(&mut at), arg(&mut bp), arg(&mut lp)])?;
            Some((beta, lambda, plain))
        } else {
            None
        };
        if let Some((beta, _, plain)) = loud.as_ref() {
            let (mut enc, mut cb, mut yp, mut bp, mut zp, mut vp) = (words.enc, words.read_bias, lift.device_ptr(), beta.device_ptr(), z.device_ptr(), plain.device_ptr());
            self.launch("field_tied_face_sharp", Self::cells(t64 * a as u64), THREADS, &mut [arg(words), arg(&mut enc), arg(&mut cb), arg(&mut yp), arg(&mut bp), arg(&mut zp), arg(&mut vp)])?;
        } else {
            let (mut enc, mut cb, mut yp, mut zp) = (words.enc, words.read_bias, lift.device_ptr(), z.device_ptr());
            self.launch("field_tied_face_tiled", Self::map_grid(a, t64 as usize), THREADS, &mut [arg(words), arg(&mut enc), arg(&mut cb), arg(&mut yp), arg(&mut zp)])?;
        }
        // The cavity field (§15.3): a carried site's read less its own echo.
        if echo_has.iter().any(|&h| h != 0) {
            let mut zp = z.device_ptr();
            self.launch("field_echo_apply", Self::cells((sites * a) as u64), THREADS, &mut [arg(words), arg(&mut zp)])?;
        }
        // The chart's term on the logits at each open place of a strand's batch (`field_chart_s`,
        // `field_chart_logits`), from the last tick's charges of the bank's circles; its operands stay for the reverse.
        let chart_card = match (field.chart.as_ref(), strand_batch) {
            (Some(c), true) => {
                let (chi, cw) = facet_bufs.as_ref().map(|(x, w, _, _, _)| (x.device_ptr(), w.device_ptr())).ok_or(TowerError::Refused("the chart's operands were not uploaded before the ticks"))?;
                let (mut pp, mut cbp) = facet_bufs.as_ref().and_then(|f| f.4.as_ref()).map_or((0u64, 0u64), |(p, b)| (p.device_ptr(), b.device_ptr()));
                let sb = self.timed(Kind::Alloc, || self.take::<i64>((sites * c.width).max(1))).map_err(device)?;
                let pqm = ticks[if kept { d.ticks - 1 } else { 0 }].pqm.device_ptr();
                let (cc, bb, jj) = (d.carry as u32, c.circles as u32, c.width as u32);
                let (mut qp, mut c1, mut b1, mut j1, mut wp, mut sp) = (pqm, cc, bb, jj, cw, sb.device_ptr());
                self.launch("field_chart_s", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut qp), arg(&mut c1), arg(&mut b1), arg(&mut j1), arg(&mut wp), arg(&mut sp), arg(&mut pp), arg(&mut cbp)])?;
                let (mut j2, mut xp, mut sp2, mut zp2) = (jj, chi, sb.device_ptr(), z.device_ptr());
                self.launch("field_chart_logits", Self::cells(t64 * a as u64), THREADS, &mut [arg(words), arg(&mut j2), arg(&mut xp), arg(&mut sp2), arg(&mut zp2)])?;
                Some((chi, cw, sb, pqm, cc, bb, jj))
            }
            _ => None,
        };
        let (mut zp, mut mp, mut tp) = (z.device_ptr(), masses.device_ptr(), totals.device_ptr());
        self.launch("field_face", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut zp), arg(&mut mp), arg(&mut tp)])?;
        // The fovea (the host's `field::fovea` in the strand's pass): the codes the face before it gave each place's
        // symbol, each lag's evidence and weight, each place's shares, the fovea's term on the logits, and the face again.
        let fovea_card = match (field.fovea.as_ref(), strand_batch) {
            // [realization] **The walkers** (the host's strand pass under
            // `Constitution::walkers`): her bare face (the chart's term in, the fovea's map not yet) gathered at each region's symbols on the
            // card, one scan of each region on the host, and the offers' shares and mass uploaded as the fovea's compact shares, which the map
            // reads at `2^(−16)` and the vote's bins at `2^(−63)`. No hypothesis, kind or switch kernel runs: the walk stands in their place.
            (Some(f), true) if field.walkers.is_some() => {
                let walkers = field.walkers.as_ref().ok_or(TowerError::Refused("walkers"))?;
                let m = self.card.upload(&f.k).map_err(device)?;
                let codes = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                let (mut mp1, mut tp1, mut cp1) = (masses.device_ptr(), totals.device_ptr(), codes.device_ptr());
                self.launch("field_fovea_codes", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut mp1), arg(&mut tp1), arg(&mut cp1)])?;
                let dw_f = f.width;
                // the question the operand's second half reads (where the kinds read one): each open site's act's first place and question
                let asked = f.asked;
                let head = asked && f.head;
                let (site_acts, site_quest): (Vec<u32>, Vec<u32>) = {
                    let (heard, acts) = (self.strand_heard.borrow(), self.strand_acts.borrow());
                    regions
                        .iter()
                        .enumerate()
                        .flat_map(|(r, region)| {
                            let n = heard[r] as usize;
                            let spans: &[(usize, usize, usize)] = acts.get(r).map_or(&[], Vec::as_slice);
                            (0..region.classes.len()).map(move |t| match asked && t >= n {
                                true => holonics_engine::field::question_at(spans, t - n).map_or((u32::MAX, 0), |(q, a)| (a as u32, q as u32)),
                                false => (u32::MAX, 0),
                            })
                        })
                        .unzip()
                };
                let acts_up = self.card.upload(&site_acts).map_err(device)?;
                let quest_up = self.card.upload(&site_quest).map_err(device)?;
                // `[sites][D]`, the head's mean after the whole's where the key reads the head
                let qbar = self.timed(Kind::Alloc, || self.take_zeroed::<i32>((sites * dw_f * if head { 2 } else { 1 }).max(1))).map_err(device)?;
                if asked {
                    let (mut rp, mut ap, mut qp, mut qbp) = (fread.device_ptr(), acts_up.device_ptr(), quest_up.device_ptr(), qbar.device_ptr());
                    self.launch("field_fovea_question", Self::cells((sites * dw_f) as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut ap), arg(&mut qp), arg(&mut qbp)])?;
                }
                if head {
                    // the head's end from her face's codes before the walk (`FoveaRows::head_end`), its mean by the same kernel
                    let cs = self.timed(Kind::Copy, || self.card.fetch_range(&codes, 0, sites)).map_err(device)?;
                    let (heard, acts) = (self.strand_heard.borrow(), self.strand_acts.borrow());
                    let mut ends = vec![u32::MAX; sites];
                    let mut base = 0usize;
                    for (r, region) in regions.iter().enumerate() {
                        let n = heard[r] as usize;
                        let len = region.classes.len();
                        let spans: &[(usize, usize, usize)] = acts.get(r).map_or(&[], Vec::as_slice);
                        let open = &cs[(base + n).min(base + len)..base + len];
                        for t in n..len {
                            if let Some((q, a)) = holonics_engine::field::question_at(spans, t - n) {
                                ends[base + t] = holonics_engine::field::fovea::FoveaRows::head_end(open, q, a) as u32;
                            }
                        }
                        base += len;
                    }
                    let ends_up = self.card.upload(&ends).map_err(device)?;
                    let (mut rp, mut ap, mut qp, mut qbp) = (fread.device_ptr(), ends_up.device_ptr(), quest_up.device_ptr(), qbar.device_ptr() + (sites * dw_f * std::mem::size_of::<i32>()) as u64);
                    self.launch("field_fovea_question", Self::cells((sites * dw_f) as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut ap), arg(&mut qp), arg(&mut qbp)])?;
                }
                // each region's class list (its open places' distinct classes and the unit's mark), each open site's span of it
                let (heard_n, acts_all): (Vec<u32>, Vec<Vec<(usize, usize, usize)>>) = (self.strand_heard.borrow().clone(), self.strand_acts.borrow().clone());
                let mut lists: Vec<u32> = Vec::new();
                let (mut lo, mut nn, mut off) = (vec![0u32; sites], vec![0u32; sites], vec![0u64; sites]);
                let mut index: Vec<Vec<u32>> = Vec::with_capacity(regions.len());
                let mut entries = 0u64;
                let mut base = 0usize;
                for (r, region) in regions.iter().enumerate() {
                    let n = heard_n[r] as usize;
                    let len = region.classes.len();
                    let open_classes = if n > 0 && 2 * n == len { &region.classes[..n] } else { &region.classes[n.min(len)..len] };
                    let mut list: Vec<u32> = open_classes.iter().map(|&c| c as u32).chain(std::iter::once(walkers.mark as u32)).collect();
                    list.sort_unstable();
                    list.dedup();
                    let mut at = vec![u32::MAX; a.max(walkers.mark + 1)];
                    for (j, &c) in list.iter().enumerate() {
                        if let Some(slot) = at.get_mut(c as usize) {
                            *slot = j as u32;
                        }
                    }
                    let start = lists.len() as u32;
                    for t in n..len {
                        lo[base + t] = start;
                        nn[base + t] = list.len() as u32;
                        off[base + t] = entries;
                        entries += list.len() as u64;
                    }
                    lists.extend_from_slice(&list);
                    index.push(at);
                    base += len;
                }
                let lists_up = self.timed(Kind::Copy, || self.take_up(if lists.is_empty() { &[0u32][..] } else { &lists[..] })).map_err(device)?;
                let lo_up = self.timed(Kind::Copy, || self.take_up(&lo)).map_err(device)?;
                let n_up = self.timed(Kind::Copy, || self.take_up(&nn)).map_err(device)?;
                let off_up = self.timed(Kind::Copy, || self.take_up(&off)).map_err(device)?;
                let gathered = self.timed(Kind::Alloc, || self.take::<u64>((entries as usize).max(1))).map_err(device)?;
                let (mut mp2, mut tp2, mut lp2, mut op2, mut np2, mut fp2, mut gp2) = (masses.device_ptr(), totals.device_ptr(), lists_up.device_ptr(), lo_up.device_ptr(), n_up.device_ptr(), off_up.device_ptr(), gathered.device_ptr());
                self.launch("field_walk_gather", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut mp2), arg(&mut tp2), arg(&mut lp2), arg(&mut op2), arg(&mut np2), arg(&mut fp2), arg(&mut gp2)])?;
                let face_at = self.timed(Kind::Copy, || self.card.fetch_range(&gathered, 0, entries as usize)).map_err(device)?;
                let reads = self.timed(Kind::Copy, || self.card.fetch_range(&fread, 0, sites * dw_f)).map_err(device)?;
                let qk = if asked {
                    let at = if head { sites * dw_f } else { 0 };
                    self.timed(Kind::Copy, || self.card.fetch_range(&qbar, at, sites * dw_f)).map_err(device)?
                } else {
                    Vec::new()
                };
                // one scan a region on the host (the record's §13.7: a slow variable of the strand, read at the batch's own crossing)
                let keep_walk = g.is_some();
                let exponential = field.exponential();
                let mut bases = Vec::with_capacity(regions.len());
                let mut b0 = 0usize;
                for region in regions {
                    bases.push(b0);
                    b0 += region.classes.len();
                }
                let walked: Vec<WalkRegion> = regions
                    .par_iter()
                    .enumerate()
                    .map(|(r, region)| {
                        let n = heard_n[r] as usize;
                        let len = region.classes.len();
                        let open_classes = if n > 0 && 2 * n == len { &region.classes[..n] } else { &region.classes[n.min(len)..len] };
                        let places = len - n.min(len);
                        let first = bases[r] + n.min(len);
                        let acts: Vec<(usize, usize, usize)> = acts_all.get(r).cloned().unwrap_or_default();
                        let operands: Vec<Vec<i32>> = (0..places)
                            .map(|t| {
                                let s = first + t;
                                let mut o = reads[s * dw_f..(s + 1) * dw_f].to_vec();
                                let inside = asked && holonics_engine::field::question_at(&acts, t).is_some();
                                if inside {
                                    o.extend_from_slice(&qk[s * dw_f..(s + 1) * dw_f]);
                                } else {
                                    o.resize(2 * dw_f, 0);
                                }
                                o
                            })
                            .collect();
                        let marks = holonics_engine::field::walkers::Landmarks::of(open_classes, walkers.mark, walkers.ground);
                        let at = &index[r];
                        let face = |t: usize, c: usize| -> u64 {
                            let s = first + t;
                            match at.get(c).copied().filter(|&j| j != u32::MAX) {
                                Some(j) => face_at[(off[s] + u64::from(j)) as usize],
                                None => 0,
                            }
                        };
                        let scan = walkers.scan(exponential, &marks, &acts, &operands, &face, 0, keep_walk);
                        WalkRegion { base: bases[r], known: n.min(len), places, marks, acts, operands, scan }
                    })
                    .collect();
                // the offers as the fovea's compact shares (the symbols ascending, those past the alphabet the parafovea's) and their mass
                let preview = u32::from(f.previews());
                let per = if f.previews() { (sites * a).max(1) } else { 1 };
                let mut fcls_h = vec![0u32; sites * a];
                let mut fval_h = vec![0i64; sites * a];
                let mut fnum_h = vec![0u32; sites];
                let mut fcls2_h = vec![0u32; per];
                let mut fval2_h = vec![0i64; per];
                let mut fnum2_h = vec![0u32; if f.previews() { sites.max(1) } else { 1 }];
                let mut rho_h = vec![0i64; sites.max(1)];
                for wr in &walked {
                    for (t, offer) in wr.scan.offers.iter().enumerate() {
                        let s = wr.base + wr.known + t;
                        rho_h[s] = offer.rho;
                        for &(c, v) in &offer.shares {
                            if c < a {
                                let j = fnum_h[s] as usize;
                                fcls_h[s * a + j] = c as u32;
                                fval_h[s * a + j] = v;
                                fnum_h[s] += 1;
                            } else if f.previews() && c - a < a {
                                let j = fnum2_h[s] as usize;
                                fcls2_h[s * a + j] = (c - a) as u32;
                                fval2_h[s * a + j] = v;
                                fnum2_h[s] += 1;
                            }
                        }
                    }
                }
                let fcls = self.timed(Kind::Alloc, || self.take::<u32>((sites * a).max(1))).map_err(device)?;
                let fval = self.timed(Kind::Alloc, || self.take::<i64>((sites * a).max(1))).map_err(device)?;
                let fnum = self.timed(Kind::Alloc, || self.take::<u32>(sites.max(1))).map_err(device)?;
                let ftop = self.timed(Kind::Alloc, || self.take_zeroed::<i64>(sites.max(1))).map_err(device)?;
                let fcls2 = self.timed(Kind::Alloc, || self.take::<u32>(per)).map_err(device)?;
                let fval2 = self.timed(Kind::Alloc, || self.take::<i64>(per)).map_err(device)?;
                let fnum2 = self.timed(Kind::Alloc, || self.take::<u32>(fnum2_h.len())).map_err(device)?;
                let rho = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                self.timed(Kind::Copy, || {
                    self.card.write(&fcls, 0, &fcls_h)?;
                    self.card.write(&fval, 0, &fval_h)?;
                    self.card.write(&fnum, 0, &fnum_h)?;
                    self.card.write(&fcls2, 0, &fcls2_h)?;
                    self.card.write(&fval2, 0, &fval2_h)?;
                    self.card.write(&fnum2, 0, &fnum2_h)?;
                    self.card.write(&rho, 0, &rho_h)
                })
                .map_err(device)?;
                let (mut mp4, mut fc4, mut fv4, mut fn4, mut zp4) = (m.device_ptr(), fcls.device_ptr(), fval.device_ptr(), fnum.device_ptr(), z.device_ptr());
                let (mut fc24, mut fv24, mut fn24, mut pv4) = (fcls2.device_ptr(), fval2.device_ptr(), fnum2.device_ptr(), preview);
                let dw = field.declaration.width;
                self.launch_shared("field_fovea_logits", (t64 as u32).clamp(1, 65_535), THREADS, (3 * dw * std::mem::size_of::<i64>()) as u32, &mut [arg(words), arg(&mut mp4), arg(&mut fc4), arg(&mut fv4), arg(&mut fn4), arg(&mut zp4), arg(&mut fc24), arg(&mut fv24), arg(&mut fn24), arg(&mut pv4)])?;
                let (mut zp5, mut mp5, mut tp5) = (z.device_ptr(), masses.device_ptr(), totals.device_ptr());
                self.launch("field_face", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut zp5), arg(&mut mp5), arg(&mut tp5)])?;
                // the walkers' shares are the vote's bins
                if let Some(bins) = heard_bins.as_ref() {
                    let (mut fc6, mut fv6, mut fn6, mut bp6) = (fcls.device_ptr(), fval.device_ptr(), fnum.device_ptr(), bins.device_ptr());
                    self.launch("field_fovea_bins", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut fc6), arg(&mut fv6), arg(&mut fn6), arg(&mut bp6)])?;
                }
                *self.walk_kept.borrow_mut() = Some(WalkKept { lists: lists_up, lo: lo_up, n: n_up, off: off_up, entries: entries as usize, lo_host: lo, n_host: nn, off_host: off, lists_host: lists, face: face_at, rho: rho.device_ptr(), regions: walked });
                *self.fovea_run.borrow_mut() = None;
                *self.fovea_key.borrow_mut() = None;
                *self.fovea_slip.borrow_mut() = None;
                *self.fovea_fig.borrow_mut() = None;
                *self.switch_layout.borrow_mut() = None;
                // (the hypotheses' buffers, one word each and unread: no kind, centre or switch stands under the walk)
                let one_u32 = || self.timed(Kind::Alloc, || self.take_zeroed::<u32>(1)).map_err(device);
                let one_i64 = || self.timed(Kind::Alloc, || self.take_zeroed::<i64>(1)).map_err(device);
                let one_i128 = || self.timed(Kind::Alloc, || self.take_zeroed::<i128>(1)).map_err(device);
                let (pcls, ps) = (one_u32()?, one_i64()?);
                let (pw, weights, wmir, ftot, none) = (one_i128()?, one_i128()?, one_i128()?, one_i128()?, one_i128()?);
                let tkind = one_u32()?;
                let weigh_up = self.card.upload(&[0i32][..]).map_err(device)?;
                Some((m, fcls, fval, fnum, ftop, (fcls2, fval2, fnum2, preview), (pcls, ps, 0u32), (pw, weights, wmir, ftot, tkind, weigh_up, 0u32, none), (qbar, 0u32, rho, 0u32)))
            }
            (Some(f), true) => {
                let m = self.card.upload(&f.k).map_err(device)?;
                let codes = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                let weights = self.timed(Kind::Alloc, || self.take_zeroed::<i128>((sites * a).max(1))).map_err(device)?;
                let none = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
                let fcls = self.timed(Kind::Alloc, || self.take::<u32>((sites * a).max(1))).map_err(device)?;
                let fval = self.timed(Kind::Alloc, || self.take::<i64>((sites * a).max(1))).map_err(device)?;
                let fnum = self.timed(Kind::Alloc, || self.take::<u32>(sites.max(1))).map_err(device)?;
                let ftop = self.timed(Kind::Alloc, || self.take::<i64>(sites.max(1))).map_err(device)?;
                // the parafovea's weights and shares where the fovea previews (one word each otherwise, unread)
                let preview = u32::from(f.previews());
                let per = if f.previews() { (sites * a).max(1) } else { 1 };
                let weights2 = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(per)).map_err(device)?;
                let fcls2 = self.timed(Kind::Alloc, || self.take::<u32>(per)).map_err(device)?;
                let fval2 = self.timed(Kind::Alloc, || self.take::<i64>(per)).map_err(device)?;
                let fnum2 = self.timed(Kind::Alloc, || self.take::<u32>(if f.previews() { sites.max(1) } else { 1 })).map_err(device)?;
                let (mut mp1, mut tp1, mut cp1) = (masses.device_ptr(), totals.device_ptr(), codes.device_ptr());
                self.launch("field_fovea_codes", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut mp1), arg(&mut tp1), arg(&mut cp1)])?;
                // the prior relative to her act: each site's act's first place (the host's `act_at` over its
                // region's spans, `0xffffffff` outside every act and at a known site), its centres' log-weights, and each site's centres'
                // weights, classes and shares (one word each where the fovea holds no prior, unread)
                let hp = f.prior.len();
                // the centres' slots, the close's after them where the acts' edges stand
                // and the run from the head edge's after the close's
                // and the figures' addresses' after the units' edges', where they stand
                let hs = hp + usize::from(f.edged) + usize::from(f.head_edge) + if f.units { 2 * holonics_engine::field::fovea::UNIT_DEPTH } else { 0 } + if f.units && f.figured { holonics_engine::field::fovea::FIG_ADDRESSES } else { 0 };
                // and where the kinds read the question, each site's question's first place (`0` where none)
                let asked = !f.weigh.is_empty() && f.asked;
                // the switched series reads the question too, through its switch
                let switched = !f.switch.is_empty();
                let needq = asked || switched;
                let (site_acts, site_quest): (Vec<u32>, Vec<u32>) = {
                    let (heard, acts) = (self.strand_heard.borrow(), self.strand_acts.borrow());
                    regions
                        .iter()
                        .enumerate()
                        .flat_map(|(r, region)| {
                            let n = heard[r] as usize;
                            let spans: &[(usize, usize, usize)] = acts.get(r).map_or(&[], Vec::as_slice);
                            (0..region.classes.len()).map(move |t| match (hp > 0 || needq) && t >= n {
                                true => holonics_engine::field::question_at(spans, t - n).map_or((u32::MAX, 0), |(q, a)| (a as u32, q as u32)),
                                false => (u32::MAX, 0),
                            })
                        })
                        .unzip()
                };
                // under the running switch, each act site's act's first site (its region's
                // base, past its known stream, and the act's first place), `0xffffffff` elsewhere
                let running = !f.switch.is_empty() && f.running;
                // the split bias and the key's gain: the sites inside an act, and each act's
                // open sites (its places from the first past place 0, its region's base past its known stream), for the reverse
                let split = f.switch_biases() == 2;
                // ([the formal thread's S1] and where the switch is read at each place, whose slopes take the sites inside an act)
                *self.switch_layout.borrow_mut() = if split || !f.gain.is_empty() || f.placed {
                    let (heard, acts) = (self.strand_heard.borrow(), self.strand_acts.borrow());
                    let inside: Vec<bool> = site_acts.iter().map(|&a| a != u32::MAX).collect();
                    let mut ranges = Vec::new();
                    let mut base = 0usize;
                    for (r, region) in regions.iter().enumerate() {
                        let n = heard[r] as usize;
                        for &(_, a, b) in acts.get(r).map_or(&[][..], Vec::as_slice) {
                            let (lo, hi) = (a.max(1), b.min(n));
                            if lo < hi {
                                ranges.push(((base + n + lo) as u32, (base + n + hi) as u32));
                            } else {
                                ranges.push((0, 0));
                            }
                        }
                        base += region.classes.len();
                    }
                    Some((inside, ranges))
                } else {
                    None
                };
                let site_first: Vec<u32> = if running {
                    let heard = self.strand_heard.borrow();
                    let mut out = Vec::with_capacity(site_acts.len());
                    let mut base = 0usize;
                    for (r, region) in regions.iter().enumerate() {
                        let n = heard[r] as usize;
                        for t in 0..region.classes.len() {
                            let a = site_acts.get(base + t).copied().unwrap_or(u32::MAX);
                            out.push(if a == u32::MAX { u32::MAX } else { (base + n + a as usize) as u32 });
                        }
                        base += region.classes.len();
                    }
                    out
                } else {
                    Vec::new()
                };
                let acts_up = self.card.upload(if site_acts.is_empty() { &[u32::MAX][..] } else { &site_acts[..] }).map_err(device)?;
                let quest_up = self.card.upload(if site_quest.is_empty() { &[0u32][..] } else { &site_quest[..] }).map_err(device)?;
                let prior_up = self.card.upload(if hp == 0 { &[0i32][..] } else { &f.prior[..] }).map_err(device)?;
                let per_h = (sites * hs).max(1);
                let pw = self.timed(Kind::Alloc, || self.take::<i128>(per_h)).map_err(device)?;
                let pcls = self.timed(Kind::Alloc, || self.take::<u32>(per_h)).map_err(device)?;
                let ps = self.timed(Kind::Alloc, || self.take::<i64>(per_h)).map_err(device)?;
                // where her state weighs the hypotheses: each kind's log-weight from her read, the kind carrying the
                // top evidence and the mirrors' weights by class (one word each where unweighed, unread)
                let kk = if f.weigh.is_empty() { 0 } else { f.kinds() };
                let weigh_up = self.card.upload(if kk == 0 { &[0i32][..] } else { &f.weigh[..] }).map_err(device)?;
                let kt = self.timed(Kind::Alloc, || self.take::<i64>((sites * kk).max(1))).map_err(device)?;
                let sw = if kk == 0 { 0 } else { f.slope_width() };
                let dw_f = f.width;
                // where the kinds read the question's head, its mean read stands after the
                // question's whole in the same buffer (`[sites][D]` twice), the switch reading the first and the kinds the second
                let head = asked && f.head;
                let qbar = self.timed(Kind::Alloc, || self.take::<i32>(if needq { (sites * dw_f * if head { 2 } else { 1 }).max(1) } else { 1 })).map_err(device)?;
                if needq {
                    let (mut rp, mut ap, mut qp, mut qbp) = (fread.device_ptr(), acts_up.device_ptr(), quest_up.device_ptr(), qbar.device_ptr());
                    self.launch("field_fovea_question", Self::cells((sites * dw_f) as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut ap), arg(&mut qp), arg(&mut qbp)])?;
                }
                // the head's end at each act site, read on the host from her face's codes before the fovea (`FoveaRows::head_end`), the
                // head's mean read by the same kernel with that end in place of the act's first place
                // and where the acts' edges stand, each act site's question's first place,
                // head's end and operand's end (`[t][3]`)
                let mut site_spans: Vec<u32> = Vec::new();
                if head || f.edged {
                    let cs = self.timed(Kind::Copy, || self.card.fetch_range(&codes, 0, sites)).map_err(device)?;
                    let (heard, acts) = (self.strand_heard.borrow(), self.strand_acts.borrow());
                    let mut ends = vec![u32::MAX; sites];
                    if f.edged {
                        site_spans = vec![0; 3 * sites];
                    }
                    // where the keys read the head's strand face, each act site's face
                    // on the host from the field it reads (`Constitution::head_face`), its end the span's head edge
                    let mut faces: Vec<i32> = if f.head_face { vec![0; sites * dw_f] } else { Vec::new() };
                    let mut base = 0usize;
                    for (r, region) in regions.iter().enumerate() {
                        let n = heard[r] as usize;
                        let len = region.classes.len();
                        let spans: &[(usize, usize, usize)] = acts.get(r).map_or(&[], Vec::as_slice);
                        let open = &cs[(base + n).min(base + len)..base + len];
                        // the act's places' own classes are the known stream's (an open place carries the class it is
                        // compared with, `0` where it is not compared): the host reads its spans and the head's strand face from these
                        let open_classes = if n > 0 && 2 * n == len { &region.classes[..n] } else { &region.classes[n.min(len)..len] };
                        for t in n..len {
                            if let Some((q, a)) = holonics_engine::field::question_at(spans, t - n) {
                                let end = holonics_engine::field::fovea::FoveaRows::head_end(open, q, a);
                                ends[base + t] = end as u32;
                                if f.head_face {
                                    let k = spans.iter().position(|&(_, a2, b2)| a2 <= t - n && t - n < b2);
                                    let s0 = k.and_then(|k| holonics_engine::field::fovea::FoveaRows::span_by_earlier_act(open_classes, spans, k)).map_or_else(|| field.ruler_edges.map_or(end, |(h, _)| (q + h).min(a)), |(e, _)| e);
                                    faces[(base + t) * dw_f..(base + t + 1) * dw_f].copy_from_slice(&field.head_face(open_classes, q, s0));
                                }
                                if f.edged {
                                    // the operand off an earlier act where one maps whole, else the news change points (the host's span)
                                    let k = spans.iter().position(|&(_, a2, b2)| a2 <= t - n && t - n < b2).unwrap_or(0);
                                    let (e2, tail) = holonics_engine::field::fovea::FoveaRows::span_by_earlier_act(open_classes, spans, k).unwrap_or_else(|| (end, holonics_engine::field::fovea::FoveaRows::tail_start(open, q, a)));
                                    site_spans[3 * (base + t)..3 * (base + t) + 3].copy_from_slice(&[q as u32, e2 as u32, tail as u32]);
                                }
                            }
                        }
                        base += len;
                    }
                    let ends_up = self.card.upload(&ends).map_err(device)?;
                    let (mut rp, mut ap, mut qp, mut qbp) = (fread.device_ptr(), ends_up.device_ptr(), quest_up.device_ptr(), qbar.device_ptr() + (sites * dw_f * std::mem::size_of::<i32>()) as u64);
                    if head && f.head_face {
                        self.timed(Kind::Copy, || self.card.write(&qbar, sites * dw_f, &faces)).map_err(device)?;
                    } else if head {
                        self.launch("field_fovea_question", Self::cells((sites * dw_f) as u64), THREADS, &mut [arg(words), arg(&mut rp), arg(&mut ap), arg(&mut qp), arg(&mut qbp)])?;
                    }
                }
                let spans_up = self.card.upload(if site_spans.is_empty() { &[0u32][..] } else { &site_spans[..] }).map_err(device)?;
                let qkinds = qbar.device_ptr() + if head { (sites * dw_f * std::mem::size_of::<i32>()) as u64 } else { 0 };
                let tkind = self.timed(Kind::Alloc, || self.take::<u32>(if kk > 0 { sites.max(1) } else { 1 })).map_err(device)?;
                let wmir = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(if kk > 0 { (sites * a).max(1) } else { 1 })).map_err(device)?;
                let ftot = self.timed(Kind::Alloc, || self.take::<i128>(sites.max(1))).map_err(device)?;
                if kk > 0 {
                    let (mut rp0, mut wp0, mut k0, mut ktp0, mut sw0, mut qb0, mut ap0) = (fread.device_ptr(), weigh_up.device_ptr(), kk as u32, kt.device_ptr(), sw as u32, qkinds, acts_up.device_ptr());
                    // the run from the head edge's kind, which carries the weighing's third bias
                    let mut he0 = if f.head_edge { (3 + hp) as u32 } else { u32::MAX };
                    // [the formal thread's E1] the first unit kind (the kinds' count where none stand) and whether the head edge's bias stands
                    let (mut ub0, mut hb0) = (if f.units { f.unit_base() as u32 } else { kk as u32 }, u32::from(f.head_edge));
                    self.launch("field_fovea_kind_terms", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut rp0), arg(&mut wp0), arg(&mut k0), arg(&mut ktp0), arg(&mut sw0), arg(&mut qb0), arg(&mut ap0), arg(&mut he0), arg(&mut ub0), arg(&mut hb0)])?;
                }
                let (mut cp2, mut wp2, mut np2, mut tp2, mut w2p2, mut pv2, mut mr2) = (codes.device_ptr(), weights.device_ptr(), none.device_ptr(), ftop.device_ptr(), weights2.device_ptr(), preview, u32::from(f.mirror));
                let (mut ap2, mut pp2, mut hp2, mut pwp2, mut pcp2) = (acts_up.device_ptr(), prior_up.device_ptr(), hs as u32, pw.device_ptr(), pcls.device_ptr());
                let (mut ktp2, mut k2, mut tkp2, mut wmp2, mut ed2, mut spp2) = (kt.device_ptr(), kk as u32, tkind.device_ptr(), wmir.device_ptr(), u32::from(f.edged), spans_up.device_ptr());
                let mut he2 = u32::from(f.head_edge);
                // [the formal thread's G61] the opening unit's class, where the fovea declares one
                let mut op2 = f.opening.map_or(u32::MAX, |o| o as u32);
                // [the formal thread's E1] the units' mark, the first unit kind and the runs begun at an edge's weights by class
                let wrun = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(if f.units && kk > 0 { (sites * a).max(1) } else { 1 })).map_err(device)?;
                let (mut um2, mut ub2, mut wr2) = (if f.units && kk > 0 { f.opening.map_or(u32::MAX, |o| o as u32) } else { u32::MAX }, if f.units { f.unit_base() as u32 } else { kk as u32 }, wrun.device_ptr());
                // [the formal thread's V1] whether the keys stand, and their weights by class
                let keyed = f.units && f.keyed && kk > 0;
                let wkey = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(if keyed { (sites * a).max(1) } else { 1 })).map_err(device)?;
                let (mut ky2, mut wk2) = (u32::from(keyed), wkey.device_ptr());
                // [the formal thread's F1] the chart's ground where the slips stand, and their weights by class
                let slipping = f.units && f.slipped && kk > 0;
                let wslip = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(if slipping { (sites * a).max(1) } else { 1 })).map_err(device)?;
                let (mut gr2, mut ws2) = (if slipping { f.ground.map_or(u32::MAX, |g| g as u32) } else { u32::MAX }, wslip.device_ptr());
                // the chart's ground where the figures stand, and the runs begun at a figure's
                // weights by class
                let figuring = f.units && f.figured && kk > 0;
                let wfig = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(if figuring { (sites * a).max(1) } else { 1 })).map_err(device)?;
                let (mut fg2, mut wf2) = (if figuring { f.ground.map_or(u32::MAX, |g| g as u32) } else { u32::MAX }, wfig.device_ptr());
                self.launch("field_fovea_weights", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut cp2), arg(&mut wp2), arg(&mut np2), arg(&mut tp2), arg(&mut w2p2), arg(&mut pv2), arg(&mut mr2), arg(&mut ap2), arg(&mut pp2), arg(&mut hp2), arg(&mut pwp2), arg(&mut pcp2), arg(&mut ktp2), arg(&mut k2), arg(&mut tkp2), arg(&mut wmp2), arg(&mut ed2), arg(&mut spp2), arg(&mut he2), arg(&mut op2), arg(&mut um2), arg(&mut ub2), arg(&mut wr2), arg(&mut ky2), arg(&mut wk2), arg(&mut gr2), arg(&mut ws2), arg(&mut fg2), arg(&mut wf2)])?;
                *self.fovea_fig.borrow_mut() = figuring.then(|| (wfig, f.grade_base().unwrap_or(0) as u32));
                *self.fovea_run.borrow_mut() = (f.units && kk > 0).then_some(wrun);
                *self.fovea_key.borrow_mut() = keyed.then_some(wkey);
                *self.fovea_slip.borrow_mut() = slipping.then_some(wslip);
                let (mut wp3, mut np3, mut fc3, mut fv3, mut fn3) = (weights.device_ptr(), none.device_ptr(), fcls.device_ptr(), fval.device_ptr(), fnum.device_ptr());
                let (mut w2p3, mut fc23, mut fv23, mut fn23, mut pv3) = (weights2.device_ptr(), fcls2.device_ptr(), fval2.device_ptr(), fnum2.device_ptr(), preview);
                let (mut pwp3, mut hp3, mut psp3, mut ftp3) = (pw.device_ptr(), hs as u32, ps.device_ptr(), ftot.device_ptr());
                self.launch("field_fovea_shares", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut wp3), arg(&mut np3), arg(&mut fc3), arg(&mut fv3), arg(&mut fn3), arg(&mut w2p3), arg(&mut fc23), arg(&mut fv23), arg(&mut fn23), arg(&mut pv3), arg(&mut pwp3), arg(&mut hp3), arg(&mut psp3), arg(&mut ftp3)])?;
                let (mut mp4, mut fc4, mut fv4, mut fn4, mut zp4) = (m.device_ptr(), fcls.device_ptr(), fval.device_ptr(), fnum.device_ptr(), z.device_ptr());
                let (mut fc24, mut fv24, mut fn24, mut pv4) = (fcls2.device_ptr(), fval2.device_ptr(), fnum2.device_ptr(), preview);
                let dw = field.declaration.width;
                self.launch_shared("field_fovea_logits", (t64 as u32).clamp(1, 65_535), THREADS, (3 * dw * std::mem::size_of::<i64>()) as u32, &mut [arg(words), arg(&mut mp4), arg(&mut fc4), arg(&mut fv4), arg(&mut fn4), arg(&mut zp4), arg(&mut fc24), arg(&mut fv24), arg(&mut fn24), arg(&mut pv4)])?;
                let (mut zp5, mut mp5, mut tp5) = (z.device_ptr(), masses.device_ptr(), totals.device_ptr());
                self.launch("field_face", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut zp5), arg(&mut mp5), arg(&mut tp5)])?;
                // Under the fovea's budget (`HeardJoin::Fovea`) its shares are the second face's bins.
                if let (Some(bins), true) = (heard_bins.as_ref(), field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea)) {
                    let (mut fc6, mut fv6, mut fn6, mut bp6) = (fcls.device_ptr(), fval.device_ptr(), fnum.device_ptr(), bins.device_ptr());
                    self.launch("field_fovea_bins", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut fc6), arg(&mut fv6), arg(&mut fn6), arg(&mut bp6)])?;
                    // and its gate reads the fovea's own evidence through its weight
                    if let (Some(hr), Some((_, gt))) = (field.heard.as_ref(), heard_gate.as_ref()) {
                        let gate = self.card.upload(&hr.gate).map_err(device)?;
                        let (mut gp7, mut tp7, mut gtp7) = (gate.device_ptr(), ftop.device_ptr(), gt.device_ptr());
                        self.launch("field_fovea_gate_top", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut gp7), arg(&mut tp7), arg(&mut gtp7)])?;
                    }
                }
                drop(kt);
                // the switch's ρ at each site (`field_switch_rho`)
                let rho = self.timed(Kind::Alloc, || self.take::<i64>(if switched { sites.max(1) } else { 1 })).map_err(device)?;
                if switched {
                    let swu = self.card.upload(&f.switch).map_err(device)?;
                    // under the running switch, each site's evidence for the fovea from her
                    // own face and the fovea's bins (`field_switch_evidence`) before the switch reads it
                    let ev = self.timed(Kind::Alloc, || self.take::<i64>(if running { sites.max(1) } else { 1 })).map_err(device)?;
                    let first_up = self.card.upload(if site_first.is_empty() { &[u32::MAX][..] } else { &site_first[..] }).map_err(device)?;
                    if running {
                        let Some(bins) = heard_bins.as_ref() else {
                            return Err(TowerError::Refused("the running switch without the fovea's bins"));
                        };
                        let (mut bp, mut mpe, mut tpe, mut evp) = (bins.device_ptr(), masses.device_ptr(), totals.device_ptr(), ev.device_ptr());
                        self.launch("field_switch_evidence", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut mpe), arg(&mut tpe), arg(&mut evp)])?;
                    }
                    // the switch's key reads the head's strand face where it is so declared
                    let swq = if f.switch_head && head { qkinds } else { qbar.device_ptr() };
                    let (mut qp, mut ap, mut sp, mut rp, mut evp2, mut fp2, mut run2, mut sp2) = (swq, acts_up.device_ptr(), swu.device_ptr(), rho.device_ptr(), ev.device_ptr(), first_up.device_ptr(), u32::from(running), u32::from(split));
                    // [the formal thread's S1] her reads, where the switch is read at each place
                    let (mut frp, mut plc) = (fread.device_ptr(), u32::from(f.placed));
                    self.launch("field_switch_rho", Self::cells(t64), THREADS, &mut [arg(words), arg(&mut qp), arg(&mut ap), arg(&mut sp), arg(&mut rp), arg(&mut evp2), arg(&mut fp2), arg(&mut run2), arg(&mut sp2), arg(&mut frp), arg(&mut plc)])?;
                }
                Some((m, fcls, fval, fnum, ftop, (fcls2, fval2, fnum2, preview), (pcls, ps, hs as u32), (pw, weights, wmir, ftot, tkind, weigh_up, kk as u32, none), (qbar, sw as u32, rho, u32::from(switched))))
            }
            _ => None,
        };
        // The heard shares joined with her face under one budget (`field_heard_join`):
        // every reader after this point (the comparison's code, the writer's draw, a reading) reads the joined face; her own stays for the
        // covector.
        // Under the meet (`FoveaRows::meet`) the two receivers pool by their precisions (`field_meet_join`) in place of
        // the budget, each site's weights `α`, `β` kept for the reverse.
        let meets = field.fovea.as_ref().is_some_and(|f| f.meet) && field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea);
        let switches = field.fovea.as_ref().is_some_and(|f| !f.switch.is_empty()) && field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea);
        let mut meet_ab: Option<Pooled<'c, i128>> = None;
        // Under the walkers her face votes among what they offer (`field_vote_join`, the host's
        // `Constitution::voted_terms`), their mass `ρ` from the scan.
        let votes = field.walkers.is_some() && field.heard.as_ref().is_some_and(|hr| hr.join == holonics_engine::field::heard::HeardJoin::Fovea);
        let heard_own = match (shares_joined, heard_bins.as_ref(), heard_gate.as_ref()) {
            (true, Some(bins), Some(_)) if votes => {
                let own_m = self.timed(Kind::Alloc, || self.take::<u64>(sites * a)).map_err(device)?;
                let own_t = self.timed(Kind::Alloc, || self.take::<i128>(sites)).map_err(device)?;
                let rho = fovea_card.as_ref().map_or(0, |fc| (fc.8).2.device_ptr());
                if rho == 0 {
                    return Err(TowerError::Refused("the walkers' vote with no walk"));
                }
                let (mut bp, mut omp, mut otp, mut rp) = (bins.device_ptr(), own_m.device_ptr(), own_t.device_ptr(), rho);
                self.launch("field_vote_join", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut mp), arg(&mut tp), arg(&mut omp), arg(&mut otp), arg(&mut rp)])?;
                Some((own_m, own_t))
            }
            (true, Some(bins), Some(_)) if switches => {
                let own_m = self.timed(Kind::Alloc, || self.take::<u64>(sites * a)).map_err(device)?;
                let own_t = self.timed(Kind::Alloc, || self.take::<i128>(sites)).map_err(device)?;
                let rho = fovea_card.as_ref().map_or(0, |fc| (fc.8).2.device_ptr());
                let (mut bp, mut omp, mut otp, mut rp) = (bins.device_ptr(), own_m.device_ptr(), own_t.device_ptr(), rho);
                self.launch("field_switch_join", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut mp), arg(&mut tp), arg(&mut omp), arg(&mut otp), arg(&mut rp)])?;
                Some((own_m, own_t))
            }
            (true, Some(bins), Some(_)) if meets => {
                let own_m = self.timed(Kind::Alloc, || self.take::<u64>(sites * a)).map_err(device)?;
                let own_t = self.timed(Kind::Alloc, || self.take::<i128>(sites)).map_err(device)?;
                let ab = self.timed(Kind::Alloc, || self.take::<i128>((2 * sites).max(2))).map_err(device)?;
                let (mut bp, mut omp, mut otp, mut abp) = (bins.device_ptr(), own_m.device_ptr(), own_t.device_ptr(), ab.device_ptr());
                self.launch("field_meet_join", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut mp), arg(&mut tp), arg(&mut omp), arg(&mut otp), arg(&mut abp)])?;
                meet_ab = Some(ab);
                Some((own_m, own_t))
            }
            (true, Some(bins), Some((_, gt))) => {
                let own_m = self.timed(Kind::Alloc, || self.take::<u64>(sites * a)).map_err(device)?;
                let own_t = self.timed(Kind::Alloc, || self.take::<i128>(sites)).map_err(device)?;
                let (mut bp, mut gp, mut omp, mut otp) = (bins.device_ptr(), gt.device_ptr(), own_m.device_ptr(), own_t.device_ptr());
                self.launch("field_heard_join", Self::warps(t64), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut gp), arg(&mut mp), arg(&mut tp), arg(&mut omp), arg(&mut otp)])?;
                Some((own_m, own_t))
            }
            _ => None,
        };
        self.mark("face_launch");
        // [realization] **The ring** (the host's strand pass under `Constitution::ring`): her
        // faces as they stand (the joins above included) and her read at each open site fetched, one scan of each strand region on the
        // host, and each compared site's joined face written back over hers, so every reader after this point (the comparison's code, its
        // covector, the switch's return, a writer's draw) reads the joined face, as the host's strand pass does. Where the batch returns,
        // each region's return is taken here against the site's class (none where its weight is zero) and kept for the run's end.
        if let Some(rg) = field.ring.as_ref().filter(|r| !r.writes()) {
            let dw = field.declaration.width;
            let mut ms = self.timed(Kind::Copy, || card.fetch_range(&masses, 0, sites * a)).map_err(device)?;
            let mut ts = self.timed(Kind::Copy, || card.fetch_range(&totals, 0, sites)).map_err(device)?;
            let rs = self.timed(Kind::Copy, || card.fetch_range(&fread, 0, sites * dw)).map_err(device)?;
            let heard_n: Vec<u32> = self.strand_heard.borrow().clone();
            // each region read apart (the regions in parallel, the rows read once), its joined faces and its return gathered after
            use rayon::prelude::*;
            let rd = rg.read(field.exponential());
            let mut firsts = Vec::with_capacity(regions.len());
            let mut at = 0usize;
            for region in regions.iter() {
                firsts.push(at);
                at += region.classes.len();
            }
            let (ms_ro, ts_ro, rs_ro) = (&ms, &ts, &rs);
            let done: Vec<(Vec<(usize, Vec<u64>, i128)>, Option<Vec<i128>>)> = regions
                .par_iter()
                .enumerate()
                .map(|(r, region)| -> Result<(Vec<(usize, Vec<u64>, i128)>, Option<Vec<i128>>)> {
                    // a strand read by two streams holds its known places first and its open ones after them, each place's class the known
                    // one; the ring joins a strand's passage, as the host's strand pass does (the law's other regions read no ring there)
                    let first = firsts[r];
                    let len = region.classes.len();
                    let n = (heard_n.get(r).copied().unwrap_or(0) as usize).min(len);
                    if n == 0 || 2 * n != len {
                        return Ok((Vec::new(), None));
                    }
                    let cls: Vec<usize> = region.classes[..n].to_vec();
                    let places = cls.len();
                    let open = |i: usize| first + n + i;
                    let compared = |i: usize| i > 0 && unresolved[open(i)] != 0;
                    let reads: Vec<Vec<i32>> = (0..places).map(|i| rs_ro[open(i) * dw..(open(i) + 1) * dw].to_vec()).collect();
                    let her: Vec<Option<TowerFace>> = (0..places).map(|i| compared(i).then(|| TowerFace { masses: ms_ro[open(i) * a..(open(i) + 1) * a].iter().map(|&m| u128::from(m)).collect(), total: ts_ro[open(i)] as u128 })).collect();
                    let scan = rg.scan_with(field.exponential(), &rd, &cls, &reads, &her)?;
                    let mut writes = Vec::with_capacity(scan.compared.len());
                    for cp in &scan.compared {
                        let masses = cp.joined.masses.iter().map(|&m| u64::try_from(m).map_err(|_| TowerError::Refused("a joined mass past its carrier"))).collect::<Result<Vec<u64>>>()?;
                        writes.push((open(cp.t), masses, cp.joined.total as i128));
                    }
                    let cov = if returning {
                        let targets: Vec<usize> = (0..places).map(|i| if compared(i) && site_weight[open(i)].0 != 0 { classes[open(i)] as usize } else { holonics_engine::field::UNCOMPARED }).collect();
                        let mut c = vec![0i128; rg.len()];
                        rg.returned(field.exponential(), &cls, &targets, &reads, &scan, &mut c)?;
                        Some(c)
                    } else {
                        None
                    };
                    Ok((writes, cov))
                })
                .collect::<Result<_>>()?;
            let mut cov = returning.then(|| vec![0i128; rg.len()]);
            for (writes, c) in done {
                for (site, masses, total) in writes {
                    ms[site * a..(site + 1) * a].copy_from_slice(&masses);
                    ts[site] = total;
                }
                if let (Some(acc), Some(c)) = (cov.as_mut(), c) {
                    acc.iter_mut().zip(c).for_each(|(slot, v)| *slot += v);
                }
            }
            self.timed(Kind::Copy, || card.write(&masses, 0, &ms)).map_err(device)?;
            self.timed(Kind::Copy, || card.write(&totals, 0, &ts)).map_err(device)?;
            if let Some(c) = cov {
                let mut kept = self.ring_cov.borrow_mut();
                match kept.as_mut() {
                    Some(k) => k.iter_mut().zip(c).for_each(|(slot, v)| *slot += v),
                    None => *kept = Some(c),
                }
            }
            self.mark("ring_host");
        }
        // [the review's step 3] The level's join (`Scale::join`), on the host once her faces stand: each joined place's covector row (set
        // over her own in the reverse, as a port's) and its share at its letter (the comparison's code).
        let mut join_rows: (Vec<u32>, Vec<i64>) = (Vec::new(), Vec::new());
        let mut joined_share: Vec<Option<(u128, u128)>> = Vec::new();
        let mut joined_face: Vec<Option<TowerFace>> = Vec::new();
        if let (Some(tr), Some(tb)) = (tower.as_deref_mut(), tb) {
            let banked = field.scale.as_deref().is_some_and(|s| s.unit_bank.is_some());
            if field.scale.as_deref().is_some_and(|s| s.join || s.unit_bank.is_some()) && !tb.unit_face.is_empty() {
                if (0..sites).any(|t| unresolved[t] != 0 && classes[t] as usize >= a) {
                    return Err(TowerError::Refused("a joined open site whose class is outside the alphabet"));
                }
                let ms = self.timed(Kind::Copy, || card.fetch_range(&masses, 0, sites * a)).map_err(device)?;
                let ts = self.timed(Kind::Copy, || card.fetch_range(&totals, 0, sites)).map_err(device)?;
                // the unit bank's join in place of the level's (never both on one level)
                let (rows, shares, faces) = if banked { self.unit_bank_host(field, tr, tb, &ms, &ts, classes, unresolved, site_weight)? } else { self.unit_join_host(field, tr, tb, &ms, &ts, classes, unresolved, site_weight)? };
                join_rows = rows;
                joined_share = vec![None; sites];
                for (site, p) in shares {
                    joined_share[site] = Some(p);
                }
                joined_face = vec![None; sites];
                for (site, f) in faces {
                    joined_face[site] = Some(f);
                }
                // A level's join or a unit bank's that reaches a place the heard shares joined is not built (the
                // host refuses it: its covector is a joined face's against her logits, and under the second face her logits take only her
                // share of it).
                if let (true, Some(bins), false) = (shares_joined && heard_own.is_some(), heard_bins.as_ref(), join_rows.0.is_empty()) {
                    let at = self.timed(Kind::Copy, || self.take_up(&join_rows.0)).map_err(device)?;
                    let meets = self.timed(Kind::Alloc, || self.take_zeroed::<u32>(1)).map_err(device)?;
                    let (mut bp, mut ap, mut count, mut mp) = (bins.device_ptr(), at.device_ptr(), join_rows.0.len() as u64, meets.device_ptr());
                    self.launch("field_heard_meets", Self::cells(count), THREADS, &mut [arg(words), arg(&mut bp), arg(&mut ap), arg(&mut count), arg(&mut mp)])?;
                    if self.timed(Kind::Copy, || card.fetch_range(&meets, 0, 1)).map_err(device)?[0] != 0 {
                        return Err(TowerError::Refused("the level's join or a unit bank's at a place the heard shares joined (the second face under them is not built)"));
                    }
                }
                self.mark("join_host");
            }
        }
        // [the ring record §4] A first read's faces give each silent site's shares (the host's `shares`), which stay on the card for the second
        // read's marks; nothing is fetched. [G180] Where the pass returns, the first read then returns from those faces (below), its readings off.
        let marks = match first.as_ref() {
            Some(_) => {
                let shares = self.timed(Kind::Alloc, || self.take::<u32>((sites * a).max(1))).map_err(device)?;
                let mut sp = shares.device_ptr();
                self.launch("field_mark_shares", Self::cells((sites * a) as u64), THREADS, &mut [arg(words), arg(&mut mp), arg(&mut tp), arg(&mut sp)])?;
                Some(shares)
            }
            None => None,
        };
        if let Some(g) = g {
            // The covector's magnitude near and far, where read (§16.20).
            let shares = match reading && self.covector_shares.borrow().is_some() {
                true => Some(self.timed(Kind::Alloc, || self.take_zeroed::<i128>(2 * heads)).map_err(device)?),
                false => None,
            };
            words.dsshare = shares.as_ref().map_or(0, |b| b.device_ptr());
            // The held rows' current covectors, where read (§16.21).
            if reading && self.row_questions.borrow().is_some() {
                *self.row_cov.borrow_mut() = Some(vec![Vec::new(); ticks.len()]);
            }
            // The ports' covectors (§16.24, the host's `port_reading`): their places' faces fetched, each port's coupling read on
            // the host from the same masses and totals, its rows written over the face covector at its places.
            let mut ported: (Vec<u32>, Vec<i64>) = (Vec::new(), Vec::new());
            if regions.iter().any(|r| r.port.is_some()) {
                let ms = self.timed(Kind::Copy, || card.fetch_range(&masses, 0, sites * a)).map_err(device)?;
                let ts = self.timed(Kind::Copy, || card.fetch_range(&totals, 0, sites)).map_err(device)?;
                for (r, region) in regions.iter().enumerate() {
                    let Some(port) = region.port else { continue };
                    let first = region_off[r] as usize;
                    let wide: Vec<Vec<u128>> = (first + port.start..region_off[r + 1] as usize).map(|t| ms[t * a..(t + 1) * a].iter().map(|&v| v as u128).collect()).collect();
                    // [§16.47] A resolved place of a port at its boundary carries no face (the host's `port_faces`).
                    // [§16.47] A place past the port's stop is read and not compared: it carries no face to the reading, and its
                    // covector is zero, written as a zero row (an unported open place would take its own place's).
                    let stop = first + port.stop.unwrap_or(region_off[r + 1] as usize - first).min(region_off[r + 1] as usize - first);
                    // [§16.47] A place the port does not hear is read and not compared, as one past the stop.
                    let heard = |t: usize| t < stop && port.heard.is_none_or(|h| h[t - first]);
                    let at: Vec<(&[u128], u128)> = wide.iter().zip(first + port.start..).map(|(m, t)| if unresolved[t] != 0 && heard(t) { (m.as_slice(), ts[t] as u128) } else { (&[][..], 0) }).collect();
                    let (rows, _) = holonics_engine::field::port_reading(&at, &port)?;
                    for (k, row) in rows.into_iter().enumerate() {
                        let t = first + port.start + k;
                        if !row.is_empty() {
                            ported.0.push(t as u32);
                            ported.1.extend(row);
                        } else if !heard(t) && unresolved[t] != 0 {
                            ported.0.push(t as u32);
                            ported.1.extend(std::iter::repeat_n(0i64, a));
                        }
                    }
                }
            }
            // [the review's step 3] The join's rows set over her own covector at the places it reaches.
            ported.0.extend_from_slice(&join_rows.0);
            ported.1.extend_from_slice(&join_rows.1);
            // (the bins, the gate, its read at each place, and her own face where the shares joined it: zero under the rows)
            let heard = match (heard_bins.as_ref(), heard_gate.as_ref()) {
                (Some(bins), Some((gate, gt))) => Some((bins.device_ptr(), gate.device_ptr(), gt.device_ptr(), heard_own.as_ref().map_or(0, |(m, _)| m.device_ptr()), heard_own.as_ref().map_or(0, |(_, t)| t.device_ptr()))),
                _ => None,
            };
            self.reverse(field, words, &ticks, (&clocks, base_clock), g, &fread, &fscale, &lift, &masses, &totals, &classes, &unresolved, &site_pos, &mix_off, &mix_class, &mix_share, &site_weight, &ported, sites, pairs, tower.as_deref_mut().zip(tb), early_clocks, loud.as_ref().map(|(b, l, v)| (&**b, &**l, &**v)), heard, woven.as_ref().map(|(r, gp, st)| (r.device_ptr(), gp.device_ptr(), st.as_slice())), chart_card.as_ref().map(|(chi, _, sb, pqm, cc, bb, jj)| (*chi, *pqm, *cc, *bb, *jj, sb.device_ptr())), fovea_card.as_ref().map(|(_, fc, fv, fnum, ft, (fc2, fv2, fn2, pv), (pc, ps, hp), (pw, wt, wm, tot, tk, wu, kk, nn), (qb, sw, rho, swd))| (fc.device_ptr(), fv.device_ptr(), fnum.device_ptr(), ft.device_ptr(), (fc2.device_ptr(), fv2.device_ptr(), fn2.device_ptr(), *pv), (pc.device_ptr(), ps.device_ptr(), *hp), (pw.device_ptr(), wt.device_ptr(), wm.device_ptr(), tot.device_ptr(), tk.device_ptr(), wu.device_ptr(), *kk, nn.device_ptr()), (qb.device_ptr(), *sw, meet_ab.as_ref().map_or(0, |b| b.device_ptr()), if *swd != 0 { rho.device_ptr() } else { 0 }))))?;
            // (her tension's covectors, where they are read: each of the batch's regions takes its open sites' rows, ticks in tick order)
            if let Some(out) = self.tick_lambdas.borrow_mut().as_mut() {
                let mut raw = std::mem::take(&mut *self.lambda_raw.borrow_mut());
                raw.reverse();
                let dw = field.declaration.width;
                for r in 0..regions.len() {
                    let span = region_off[r] as usize..region_off[r + 1] as usize;
                    out.push(raw.iter().map(|s| span.clone().filter(|&t| unresolved[t] != 0).flat_map(|t| s[t * dw..(t + 1) * dw].iter().copied()).collect()).collect());
                }
                if let Some(known) = self.known_lambdas.borrow_mut().as_mut() {
                    for r in 0..regions.len() {
                        let span = region_off[r] as usize..region_off[r + 1] as usize;
                        known.push(raw.iter().map(|s| span.clone().filter(|&t| unresolved[t] == 0).flat_map(|t| s[t * dw..(t + 1) * dw].iter().copied()).collect()).collect());
                    }
                }
            }
            // Where `E_w` takes its covector from its consumers alone, a second
            // reverse with her face withheld at every closing place (weight zero, as a place read and not compared), into a covector of its
            // own and the level's own scratch, read to the medium's covector at the ticks' start and no further (the host's
            // `strand_returned_core` without the ring).
            let full_dx = self.ring_dx.borrow_mut().take();
            let consumers_dx = match (field.ring.as_ref(), full_dx.is_some()) {
                (Some(rg), true) if rg.consumers => {
                    if field.walkers.is_some() || !ported.0.is_empty() {
                        return Err(TowerError::Refused("the write-back read from its consumers beside the walkers or a port's rows (not built)"));
                    }
                    // what the reverse adds into before the medium's covector is fetched, kept as the first reverse left it: the host's
                    // covectors of the chart, the fovea, its weighing and prior, the switch and its rows, the heard rows and the walkers, and the
                    // facets' drive sums on the card (given scratch below)
                    let kept_cells = (
                        self.chart_cov.borrow().clone(),
                        self.fovea_cov.borrow().clone(),
                        self.weigh_cov.borrow().clone(),
                        self.prior_cov.borrow().clone(),
                        self.switch_cov.borrow().clone(),
                        self.switch_rows_out.borrow().clone(),
                        self.heard_cov.borrow().clone(),
                        self.walk_cov.borrow().clone(),
                        *self.facet.borrow(),
                    );
                    let facet_scratch = match (field.chart.as_ref(), self.facet.borrow_mut().as_mut()) {
                        (Some(c), Some(fc)) => {
                            let dw2 = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(c.w.len().max(1))).map_err(device)?;
                            let dc2 = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(c.chi.len().max(1))).map_err(device)?;
                            (fc.dw, fc.dchi) = (dw2.device_ptr(), dc2.device_ptr());
                            Some((dw2, dc2))
                        }
                        _ => None,
                    };
                    let mut sw2 = site_weight.to_vec();
                    for (_, first, n, _, w) in self.ring_written.borrow().as_ref().map_or(&[][..], Vec::as_slice) {
                        for &(t, _) in &w.closes {
                            if let Some(slot) = sw2.get_mut(first + n + t) {
                                *slot = (0, 1);
                            }
                        }
                    }
                    let g2 = self.timed(Kind::Alloc, || self.take_zeroed::<i128>(g.len())).map_err(device)?;
                    let kept_level = match tower.as_deref_mut() {
                        Some(tr) => {
                            let scratch = |b: &Option<Pooled<'c, i128>>| -> Result<Option<Pooled<'c, i128>>> { b.as_ref().map(|b| self.timed(Kind::Alloc, || self.take_zeroed::<i128>(b.len())).map_err(device)).transpose() };
                            let (c2, gg2) = (scratch(&tr.cg)?, scratch(&tr.gg)?);
                            let kept = (tr.cwords, std::mem::replace(&mut tr.cg, c2), std::mem::replace(&mut tr.gg, gg2));
                            // (the level's kernels add into its covector through their words' pointer too)
                            tr.cwords.gcov = tr.cg.as_ref().map_or(0, |b| b.device_ptr());
                            Some(kept)
                        }
                        None => None,
                    };
                    // the kernels that add into the material's covector through their words' pointers (its own and each ring's fades', the
                    // second fades') take the scratch covector's
                    let mut w2 = *words;
                    let lay = field.layout();
                    w2.gcov = g2.device_ptr();
                    if w2.gfade != 0 {
                        w2.gfade = g2.device_ptr() + 16 * lay.fade as u64;
                    }
                    let kept_second = self.second_fade.get();
                    if let Some(mut s2) = kept_second.filter(|s2| s2.gfade != 0) {
                        s2.gfade = g2.device_ptr() + 16 * lay.twin_fade as u64;
                        self.second_fade.set(Some(s2));
                    }
                    self.dx_only.set(true);
                    let second = self.reverse(field, &mut w2, &ticks, (&clocks, base_clock), &g2, &fread, &fscale, &lift, &masses, &totals, &classes, &unresolved, &site_pos, &mix_off, &mix_class, &mix_share, &sw2, &ported, sites, pairs, tower.as_deref_mut().zip(tb), None, loud.as_ref().map(|(b, l, v)| (&**b, &**l, &**v)), heard, woven.as_ref().map(|(r, gp, st)| (r.device_ptr(), gp.device_ptr(), st.as_slice())), chart_card.as_ref().map(|(chi, _, sb, pqm, cc, bb, jj)| (*chi, *pqm, *cc, *bb, *jj, sb.device_ptr())), fovea_card.as_ref().map(|(_, fc, fv, fnum, ft, (fc2, fv2, fn2, pv), (pc, ps, hp), (pw, wt, wm, tot, tk, wu, kk, nn), (qb, sw, rho, swd))| (fc.device_ptr(), fv.device_ptr(), fnum.device_ptr(), ft.device_ptr(), (fc2.device_ptr(), fv2.device_ptr(), fn2.device_ptr(), *pv), (pc.device_ptr(), ps.device_ptr(), *hp), (pw.device_ptr(), wt.device_ptr(), wm.device_ptr(), tot.device_ptr(), tk.device_ptr(), wu.device_ptr(), *kk, nn.device_ptr()), (qb.device_ptr(), *sw, meet_ab.as_ref().map_or(0, |b| b.device_ptr()), if *swd != 0 { rho.device_ptr() } else { 0 }))));
                    self.dx_only.set(false);
                    self.second_fade.set(kept_second);
                    if let (Some(tr), Some((cw, cg, gg))) = (tower.as_deref_mut(), kept_level) {
                        (tr.cwords, tr.cg, tr.gg) = (cw, cg, gg);
                    }
                    drop(facet_scratch);
                    *self.chart_cov.borrow_mut() = kept_cells.0;
                    *self.fovea_cov.borrow_mut() = kept_cells.1;
                    *self.weigh_cov.borrow_mut() = kept_cells.2;
                    *self.prior_cov.borrow_mut() = kept_cells.3;
                    *self.switch_cov.borrow_mut() = kept_cells.4;
                    *self.switch_rows_out.borrow_mut() = kept_cells.5;
                    *self.heard_cov.borrow_mut() = kept_cells.6;
                    *self.walk_cov.borrow_mut() = kept_cells.7;
                    *self.facet.borrow_mut() = kept_cells.8;
                    second?;
                    Some(self.ring_dx.borrow_mut().take().ok_or(TowerError::Refused("a second reverse that fetched no medium's covector"))?)
                }
                _ => None,
            };
            *self.ring_dx.borrow_mut() = full_dx;
            // [arm A] The ring's return from the medium's covector at its sources, each region's into the run's ring covector.
            if let (Some(rg), Some(written), Some(dx)) = (field.ring.as_ref(), self.ring_written.borrow_mut().take(), self.ring_dx.borrow_mut().take()) {
                use rayon::prelude::*;
                let (dx_ro, cx_ro) = (&dx, consumers_dx.as_ref().unwrap_or(&dx));
                let covs: Vec<Vec<i128>> = written
                    .par_iter()
                    .map(|(_, first, n, cls, w)| -> Result<Vec<i128>> {
                        let split = |v: &[i64]| -> (Vec<Vec<i64>>, Vec<Vec<i64>>) { ((0..*n).map(|t| v[(first + t) * dw..(first + t + 1) * dw].to_vec()).collect(), (0..*n).map(|t| v[(first + n + t) * dw..(first + n + t + 1) * dw].to_vec()).collect()) };
                        let ((dk, dop), (ck, cop)) = (split(dx_ro), split(cx_ro));
                        let mut c = vec![0i128; rg.len()];
                        rg.returned_written_from(field.exponential(), cls, w, &dk, &dop, &ck, &cop, &mut c)?;
                        Ok(c)
                    })
                    .collect::<Result<_>>()?;
                let mut kept = self.ring_cov.borrow_mut();
                for c in covs {
                    match kept.as_mut() {
                        Some(k) => k.iter_mut().zip(c).for_each(|(slot, v)| *slot += v),
                        None => *kept = Some(c),
                    }
                }
            }
            // The facets' drive returned over every tick joins the chart's covector, its columns then its symbols' side.
            if let Some((_, _, dwd, dchid, _)) = facet_bufs.as_ref() {
                let c = field.chart.as_ref().ok_or(TowerError::Refused("a facet's drive returned on a field with no chart"))?;
                let mut drive = self.timed(Kind::Copy, || self.card.fetch_range(dwd, 0, c.w.len())).map_err(device)?;
                drive.extend(self.timed(Kind::Copy, || self.card.fetch_range(dchid, 0, c.chi.len())).map_err(device)?);
                let mut held = self.chart_cov.borrow_mut();
                match held.as_mut() {
                    Some(sum) => {
                        for (s, v) in sum.iter_mut().zip(drive) {
                            *s += v;
                        }
                    }
                    None => *held = Some(drive),
                }
            }
            if let Some(cov) = self.row_cov.borrow_mut().take() {
                let span = 2 * n;
                let mut out = self.row_out.borrow_mut();
                for (r, _) in regions.iter().enumerate() {
                    let first = region_off[r] as usize;
                    for row in out[at_region + r].iter_mut() {
                        let at = (row.head as usize * sites + first + row.site as usize) * span;
                        row.covector = cov[row.tick as usize][at..at + span].to_vec();
                    }
                }
            }
            if let Some(buffer) = shares {
                let cells = self.timed(Kind::Copy, || self.card.fetch_range(&*buffer, 0, 2 * heads)).map_err(device)?;
                if let Some(total) = self.covector_shares.borrow_mut().as_mut() {
                    for (t, c) in total.iter_mut().zip(cells) {
                        *t += c;
                    }
                }
            }
            words.dsshare = 0;
        }
        self.mark("reverse_launch");
        self.status(&status)?;
        self.mark("status_wait");
        if let Some(out) = first {
            *out = marks;
            return Ok((Vec::new(), Vec::new(), Rows::new(), Vec::new()));
        }
        // [realization] The training path's faces (`narrow`, no port, no logits, no kept rows): each open site's
        // mass at its class and its total, `(m_c, T)`, the words the learner's comparison reads of a face, gathered on the card and fetched alone
        // (8 and 16 octets a site, where the whole faces are 8 octets a site and class). The same pairs as the whole faces give.
        if self.narrow.get() && keep.is_none() && !logits && regions.iter().all(|r| r.port.is_none()) {
            if (0..sites).any(|t| unresolved[t] != 0 && classes[t] as usize >= a) {
                return Err(TowerError::Refused("an open site whose class is outside the alphabet"));
            }
            let picked = self.timed(Kind::Alloc, || self.take::<u64>(sites.max(1))).map_err(device)?;
            let (mut mp, mut pp) = (masses.device_ptr(), picked.device_ptr());
            self.launch("field_face_at_class", Self::cells(sites as u64), THREADS, &mut [arg(words), arg(&mut mp), arg(&mut pp)])?;
            let picked = self.timed(Kind::Copy, || card.fetch_range(&picked, 0, sites)).map_err(device)?;
            let totals = self.timed(Kind::Copy, || card.fetch_range(&totals, 0, sites)).map_err(device)?;
            let mut out = self.narrow_out.borrow_mut();
            // [the review's step 3] a joined place is read at its joined share
            for r in 0..regions.len() {
                let span = region_off[r] as usize..region_off[r + 1] as usize;
                out.push(span.map(|t| (unresolved[t] != 0).then(|| joined_share.get(t).copied().flatten().unwrap_or((u128::from(picked[t]), totals[t] as u128)))).collect());
            }
            return Ok((Vec::new(), Vec::new(), Rows::new(), Vec::new()));
        }
        let masses = self.timed(Kind::Copy, || card.fetch_range(&masses, 0, sites * a)).map_err(device)?;
        let totals = self.timed(Kind::Copy, || card.fetch_range(&totals, 0, sites)).map_err(device)?;
        let zs = if logits { self.timed(Kind::Copy, || card.fetch_range(&z, 0, sites * a)).map_err(device)? } else { Vec::new() };
        // The kept rows: each named site's row of each still head at the last tick, with its shares.
        let mut rows = Rows::new();
        if let Some(keep) = keep {
            let tick = &ticks[ticks.len() - 1];
            for &i in keep {
                if i >= sites {
                    return Err(TowerError::Refused("a landmark site outside its region"));
                }
                let mut heads_rows = Vec::new();
                for h in (0..heads).filter(|h| h % d.frames < d.still) {
                    let row = self.timed(Kind::Copy, || card.fetch_range(&tick.e, h * pairs + i * sites, sites)).map_err(device)?;
                    // A row's shares make its whole, `2^63` (§14.11): the host holds the same mass.
                    heads_rows.push((row.into_iter().enumerate().filter(|&(_, e)| e != 0).map(|(j, e)| (j as u32, e)).collect(), 1u64 << SHARE_BITS));
                }
                rows.push(heads_rows);
            }
        }
        // The echoes (§15.3): the round trips' mean over the heads and the consecutive ticks, to the nearest
        // numerator (the host's `pass`).
        let mut out_echo = Vec::new();
        if logits {
            let trips = self.timed(Kind::Copy, || card.fetch_range(&trips, 0, sites)).map_err(device)?;
            let read = ((d.ticks.saturating_sub(1) * d.heads).max(1)) as u128;
            for r in 0..regions.len() {
                out_echo.push((region_off[r] as usize..region_off[r + 1] as usize).map(|t| ((trips[t] as u128 + read / 2) / read) as u64).collect());
            }
        }
        let (mut out, mut out_z) = (Vec::with_capacity(regions.len()), Vec::new());
        for r in 0..regions.len() {
            let span = region_off[r] as usize..region_off[r + 1] as usize;
            // [the review's step 3] a joined place reads its joined face
            out.push(span.clone().map(|t| (unresolved[t] != 0).then(|| joined_face.get_mut(t).and_then(Option::take).unwrap_or_else(|| TowerFace { masses: masses[t * a..(t + 1) * a].iter().map(|&v| v as u128).collect(), total: totals[t] as u128 }))).collect());
            if logits {
                out_z.push(span.map(|t| (unresolved[t] != 0).then(|| zs[t * a..(t + 1) * a].to_vec())).collect());
            }
        }
        // The lanes' scales by stage, each region's open sites in site order.
        if let Some(out) = self.tick_scales.borrow_mut().as_mut() {
            let lanes = field.declaration.lanes;
            let stages = stage_scales.unwrap_or_default();
            for r in 0..regions.len() {
                let span = region_off[r] as usize..region_off[r + 1] as usize;
                out.push(stages.iter().map(|s| span.clone().filter(|&t| unresolved[t] != 0).flat_map(|t| s[t * lanes..(t + 1) * lanes].iter().copied()).collect()).collect());
            }
        }
        // Her tension's pair charts at the known sites by tick, each region's in site order.
        if let (Some(out), Some(stages)) = (self.known_pairs.borrow_mut().as_mut(), known_rows.as_ref()) {
            for r in 0..regions.len() {
                let span = region_off[r] as usize..region_off[r + 1] as usize;
                out.push(stages.iter().map(|s| span.clone().filter(|&t| unresolved[t] == 0).flat_map(|t| s[t * dw..(t + 1) * dw].iter().copied()).collect()).collect());
            }
        }
        // Her tension's pair charts by tick, each region's open rows in site order.
        if let Some(out) = self.tick_pairs.borrow_mut().as_mut() {
            let stages = pair_rows.unwrap_or_default();
            let mut row = 0usize;
            for r in 0..regions.len() {
                let open = (region_off[r] as usize..region_off[r + 1] as usize).filter(|&t| unresolved[t] != 0).count();
                out.push(stages.iter().map(|s| s[row * dw..(row + open) * dw].to_vec()).collect());
                row += open;
            }
        }
        // [P57 item 2] The charts by stage, each region's open rows in site order.
        if let Some(out) = self.tick_charts.borrow_mut().as_mut() {
            let stages = stage_rows.unwrap_or_default();
            let mut row = 0usize;
            for r in 0..regions.len() {
                let open = (region_off[r] as usize..region_off[r + 1] as usize).filter(|&t| unresolved[t] != 0).count();
                out.push(stages.iter().map(|s| s[row * dw..(row + open) * dw].to_vec()).collect());
                row += open;
            }
        }
        Ok((out, out_z, rows, out_echo))
    }

    /// The batch's refusals, read off the card.
    pub(crate) fn status(&self, status: &CardBuffer<'c, u32>) -> Result<()> {
        let bits = self.timed(Kind::Copy, || self.card.fetch(status)).map_err(device)?[0];
        if bits == 0 {
            return Ok(());
        }
        let names = [(1, "a sum outgrew its 128-bit carrier"), (2, "a released value outgrew its 64-bit carrier"), (4, "a released value outgrew its 32-bit carrier"), (8, "a current's covector outgrew its 128-bit carrier"), (16, "a moment's strand outruns its resident ring or skin"), (32, "a contact's key return outgrew its carrier"), (64, "a temperature past its carrier (2^(−23) to 2^7)"), (128, "a skin read from the clock's store where its fill formed none")];
        let named: Vec<&str> = names.iter().filter(|(b, _)| bits & b != 0).map(|(_, n)| *n).collect();
        Err(TowerError::Realization(format!("the card refused the field: {}", named.join("; "))))
    }
}

/// **Everything a region of `sites` sites allocates in a batch**
/// ([`Resident::batch`], `tick`, `reverse`): each kept tick's carriers (the chart's read and scale,
/// the word and the value and their framed copies, the word's powers, the classes and members, the
/// masses, the current, the pair contact's read, scale and drives), its class offsets and its weights
/// `H·S²` (their dense reservation), the opening's carried mixtures at most one share a class, the
/// face's carriers, and on a return the reverse's per-site covectors and the contact's return `δs`
/// (`S²` on 128 bits). Measured November 1: sized by the weights and the contact's return alone, a
/// batched release's per-site carriers took the board to 13,372 MiB; sized by its carriers too, the
/// same release peaked at 11,256 MiB.
pub fn region_octets(d: &Declaration, returning: bool, sites: usize, definite: usize) -> u64 {
    read_octets(d, returning, false, sites) + skin_octets(d, sites, definite).0
}

/// [`region_octets`] for a read of `logits` too: a logits read keeps every tick and its shares (the echo's
/// round trips of consecutive ticks, §15.3), as a return does.
pub fn read_octets(d: &Declaration, returning: bool, echo: bool, sites: usize) -> u64 {
    let (dw, m2, f, a, h, span) = (d.width as u64, 2 * d.complex() as u64, d.contacts as u64, d.alphabet as u64, d.heads as u64, 2 * d.modes as u64);
    let kept = returning || echo;
    let ticks_kept = if kept { d.ticks as u64 } else { 1 };
    // Per site a kept tick adds the row's least bit, its class and its place in the lists, its prefix sums'
    // row (words and values on 128 bits, a count) and its crowd shares (`crowd_slots` words a head).
    let slots = crowd_slots(d.reach) as u64;
    // A receiver's probes: their number, their classes, and its place among the probers of each (`2^b − 1`).
    let probe_site = 4 * h * (1 + 2 * (1u64 << d.class_trits()));
    // The chart's and the pair contact's scales are one a lane (§16.40).
    let lanes = d.lanes as u64;
    // The carry circles' charts' reads `[t][2C]` (64 bits), and their gate, scan operand and coupled drive `[t][2C]` each
    // (32 bits: the gate since November 19, the operand and the drive since November 21).
    let carry_site = (16 + 8 + 8 + 8) * d.carry as u64;
    // The pump's chart read `[t][2C]` (64 bits) and its `η` `[t][2C]` (32 bits) a tick, and its covector `[t][2C]` on the return.
    let pump_site = if d.pump { 24 * d.carry as u64 } else { 0 };
    let carry_site = carry_site + pump_site;
    // The triads' chart read `[t][6J]` and their products `p` and `c^T` `[t][2J]` each, kept a tick.
    let triad_site = 8 * 10 * d.triads as u64;
    let tick_site = triad_site + carry_site + 4 * dw + 16 * lanes + 8 * 2 * m2 + 2 * 8 * h * span + 16 * h + 8 * h + 4 * h + 4 * h + 8 * m2 + 4 * dw + 16 * lanes + 3 * 8 * f + (2 * 16 * span + 8) * h + 8 * h * slots + probe_site + 4 * h * span + 8 * h * span + 4 * h * span + 16 * h;
    let tick_fixed = tick_fixed_octets(d);
    // The face: its read, scale, logits, masses and total, and (§16.26) the lift and its covector.
    let face_site = 8 * dw + 4 * dw + 16 * lanes + 8 * a + 8 * a + 16 + 16 + 2 * 8 * dw;
    // A site's carried mixture, definite bit, echo (a flag, `B` and logits) and the round trips.
    let mixture_site = 5 + 2 * 4 * a + 9 + 8 * a + 16;
    // The moments: the pass's values `[t][2M]`, and a mode's strands, moments, prefix sums and admission
    // (112 octets a site), batched over the modes.
    let tm = d.moment_modes() as u64;
    // The skin's site addresses: three words a (paced head, mode, site) for the pass's clock and each kept tick's own.
    let address_site = 24 * d.paced_heads() as u64 * d.modes as u64 * (ticks_kept + 1);
    let moment_site = if tm > 0 { 8 * m2 + 112 * tm } else { 0 };
    let moment_site = moment_site + address_site;
    // The reverse adds its covectors (the triads' `δc^T` `[t][2J]` and `δabg` `[t][6J]` among them), the values' sum over the ticks and the
    // moments' return, and the crowds' two difference arrays.
    // The circles' pair part `h` `[t][2C]` on 64 bits beside their covector (it had stood on 128 bits, uncounted).
    let reverse_site = if returning { 8 * 8 * d.triads as u64 + 16 * d.carry as u64 + 16 * d.carry as u64 + if d.pump { 16 * d.carry as u64 } else { 0 } + 8 * m2 + 8 * a + 5 * 8 * dw + 3 * 8 * f + 8 * m2 + 8 * h * span + 2 * 8 * m2 + 16 * m2 + 2 * 16 * span + 112 * tm } else { 0 };
    // [the ring record §4] A field that reads twice holds its first read's shares `[t][A]` through the second read, and its return the marked
    // sites' list and `release(α_b dx, 24)` in each of the three encodings (`[3][t][D]` at most). [G180] Where both reads return, the first
    // leaves the base clock's two covectors from the opening's comparison (`[p][t]` on 128 bits each) for the second; the reads' own carriers
    // are each read's, one read at a time.
    let mark_site = if d.mark { 4 * a + if returning { 4 + 3 * 8 * dw + 2 * 16 * d.paced_heads() as u64 } else { 0 } } else { 0 };
    let (s, pairs) = (sites as u64, (sites * sites) as u64);
    // The shares are kept for a return and an echo; the reverse holds one head's covector a pair on 64 bits.
    let weights = h * 8 * pairs * if returning { 2 } else { 1 };
    ticks_kept * (weights + s * tick_site + tick_fixed) + s * (face_site + mixture_site + moment_site + reverse_site + mark_site + 8 * m2) + if returning { 24 * pairs } else { 0 }
}

/// A kept tick's octets a region beside its sites': the carrier's width (one word), the class
/// offsets `H (2·3^b + 1)` words (each class's definite members and the rest) and the prefix sums'
/// extra row (a region's `S + 1` rows, §14.10), which the reverse's difference arrays share.
pub(crate) fn tick_fixed_octets(d: &Declaration) -> u64 {
    4 + 4 * d.heads as u64 * (2 * d.classes() as u64 + 1) + 4 * d.heads as u64 * (d.classes() as u64 + 1) + (2 * 16 * 2 * d.modes as u64 + 8) * d.heads as u64 + 2 * 16 * 2 * d.modes as u64
}

/// An encoding's entries sorted by the row they opened on (`rows` holds each entry's row, site and
/// share, `rows_n` the encoding's rows), and each row's entries cut into segments of at most
/// `OUTER_TILE` (each its row, first and end in the sorted entries): one thread a segment and a column.
pub(crate) fn encoding_partition(rows: &[(usize, u32, u32)], rows_n: usize) -> (Vec<u32>, Vec<u32>, Vec<u32>) {
    let mut rows_off = vec![0u32; rows_n + 1];
    for &(row, _, _) in rows {
        rows_off[row + 1] += 1;
    }
    for row in 0..rows_n {
        rows_off[row + 1] += rows_off[row];
    }
    let mut filled = rows_off.clone();
    let mut rows_sites = vec![0u32; rows.len()];
    let mut rows_shares = vec![0u32; rows.len()];
    for &(row, t, w) in rows {
        rows_sites[filled[row] as usize] = t;
        rows_shares[filled[row] as usize] = w;
        filled[row] += 1;
    }
    let mut segments: Vec<u32> = Vec::new();
    for row in 0..rows_n {
        let (from, to) = (rows_off[row], rows_off[row + 1]);
        let mut at = from;
        while at < to {
            let end = to.min(at + OUTER_TILE as u32);
            segments.extend([row as u32, at, end]);
            at = end;
        }
    }
    (rows_sites, rows_shares, segments)
}

/// The batches of whole regions, in order, each batch's allocations within `budget`; a region whose
/// allocations alone pass the budget is refused.
pub fn batches(lengths: &[usize], octets: &dyn Fn(usize) -> u64, budget: u64) -> Result<Vec<std::ops::Range<usize>>> {
    batches_of(lengths, &lengths.iter().map(|&n| octets(n)).collect::<Vec<_>>(), budget)
}

/// [`batches`] from each region's own need (`needs[i]` for region `i` of `lengths[i]` sites).
pub fn batches_of(lengths: &[usize], needs: &[u64], budget: u64) -> Result<Vec<std::ops::Range<usize>>> {
    let mut out = Vec::new();
    let (mut from, mut taken) = (0usize, 0u64);
    for (i, &n) in lengths.iter().enumerate() {
        let need = needs[i];
        if need > budget {
            return Err(TowerError::Realization(format!("a region of {n} sites needs {need} octets, past the card's batch budget of {budget}")));
        }
        if taken + need > budget {
            out.push(from..i);
            from = i;
            taken = 0;
        }
        taken += need;
    }
    if from < lengths.len() {
        out.push(from..lengths.len());
    }
    Ok(out)
}

impl Realization for Resident<'_> {
    fn read_and_return(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<i128>)> {
        let (faces, _, g, _, _) = self.run(field, regions, true, false, None)?;
        Ok((faces, g))
    }

    /// [realization] The faces' masses at their classes and their totals gathered on the card (`narrow`, read
    /// at the batch's end), the whole faces where a region has a port (its coupling reads every class of its places).
    fn read_and_return_at_class(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<(u128, u128)>>>, Vec<i128>)> {
        if regions.iter().any(|r| r.port.is_some()) {
            let (faces, g) = self.read_and_return(field, regions)?;
            return Ok((holonics_engine::field::faces_at_class(&faces, regions), g));
        }
        self.narrow_out.borrow_mut().clear();
        self.narrow.set(true);
        let run = self.run(field, regions, true, false, None);
        self.narrow.set(false);
        let (_, _, g, _, _) = run?;
        let pairs = std::mem::take(&mut *self.narrow_out.borrow_mut());
        if pairs.len() != regions.len() {
            return Err(TowerError::Refused("a narrow read that did not return one row of faces a region"));
        }
        Ok((pairs, g))
    }

    /// [realization] The training path with the opening compared in the card's own forward: its codes at
    /// every compared place gathered beside the faces' words and the covector of the same read and return.
    fn read_and_return_opening(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<(u128, u128)>>>, Vec<i128>, Vec<Vec<Option<i64>>>)> {
        self.opening_out.borrow_mut().clear();
        self.opening_wanted.set(field.declaration.opening);
        let read = self.read_and_return_at_class(field, regions);
        self.opening_wanted.set(false);
        let (at_class, g) = read?;
        let codes = std::mem::take(&mut *self.opening_out.borrow_mut());
        if field.declaration.opening && codes.len() != regions.len() {
            return Err(TowerError::Refused("an opening's read that did not return one row of codes a region"));
        }
        Ok((at_class, g, codes))
    }

    fn read_faces(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<Vec<Option<TowerFace>>>> {
        Ok(self.run(field, regions, false, false, None)?.0)
    }

    /// [measurement] The faces and the open sites' charts by stage, from one forward that keeps every tick.
    fn read_tick_charts(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i32>>>)> {
        *self.tick_charts.borrow_mut() = Some(Vec::new());
        let read = self.run(field, regions, false, true, None);
        let charts = self.tick_charts.borrow_mut().take().unwrap_or_default();
        let faces = read?.0;
        if charts.len() != regions.len() {
            return Err(TowerError::Refused("a read of the charts by stage that did not return one a region"));
        }
        Ok((faces, charts))
    }

    /// [measurement] Her tension on the card's own pass: one read and return of the passages under the law (the covector it forms is
    /// dropped), each tick's pair chart gathered at the open places in the forward and the covector each tick's reverse receives fetched
    /// before that tick returns.
    fn read_strand_tension(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<holonics_engine::field::CrossingTension>> {
        if regions.iter().any(|r| !r.strand || r.targets.is_some() || r.stretches.is_some() || r.acts.is_some()) {
            return Err(TowerError::Refused("her tension is read on whole passages read by two streams"));
        }
        *self.tick_pairs.borrow_mut() = Some(Vec::new());
        *self.tick_lambdas.borrow_mut() = Some(Vec::new());
        *self.known_pairs.borrow_mut() = Some(Vec::new());
        *self.known_lambdas.borrow_mut() = Some(Vec::new());
        self.lambda_raw.borrow_mut().clear();
        let ran = self.run(field, regions, true, false, None);
        let pairs = self.tick_pairs.borrow_mut().take().unwrap_or_default();
        let lambdas = self.tick_lambdas.borrow_mut().take().unwrap_or_default();
        let known_pairs = self.known_pairs.borrow_mut().take().unwrap_or_default();
        let known_lambdas = self.known_lambdas.borrow_mut().take().unwrap_or_default();
        self.lambda_raw.borrow_mut().clear();
        let faces = ran?.0;
        if pairs.len() != regions.len() || lambdas.len() != regions.len() || faces.len() != regions.len() || known_pairs.len() != regions.len() || known_lambdas.len() != regions.len() {
            return Err(TowerError::Refused("a read of her tension that did not return one a region"));
        }
        Ok(regions
            .iter()
            .zip(faces)
            .zip(pairs.into_iter().zip(lambdas))
            .zip(known_pairs.into_iter().zip(known_lambdas))
            .map(|(((r, fs), (read, lambda)), (known_read, known_lambda))| holonics_engine::field::CrossingTension {
                lambda,
                read,
                known_lambda,
                known_read,
                codes: (0..r.classes.len()).map(|t| if t == 0 { None } else { fs.get(t).and_then(Option::as_ref).map(|f| f.code(r.classes[t])) }).collect(),
                ..Default::default()
            })
            .collect())
    }

    /// [measurement] The faces and the open sites' lane scales by stage, from one forward that keeps every tick.
    fn read_tick_scales(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i128>>>)> {
        *self.tick_scales.borrow_mut() = Some(Vec::new());
        let read = self.run(field, regions, false, true, None);
        let scales = self.tick_scales.borrow_mut().take().unwrap_or_default();
        let faces = read?.0;
        if scales.len() != regions.len() {
            return Err(TowerError::Refused("a read of the lane powers by stage that did not return one a region"));
        }
        Ok((faces, scales))
    }

    /// [measurement] The faces, the open sites' charts and their lane scales by
    /// stage from one forward that keeps every tick: `run` gathers the charts and fetches the scales under their own cells, so one pass with
    /// both cells set returns what the two reads return one after the other.
    fn read_tick_charts_scales(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, Vec<Vec<Vec<i32>>>, Vec<Vec<Vec<i128>>>)> {
        *self.tick_charts.borrow_mut() = Some(Vec::new());
        *self.tick_scales.borrow_mut() = Some(Vec::new());
        let read = self.run(field, regions, false, true, None);
        let charts = self.tick_charts.borrow_mut().take().unwrap_or_default();
        let scales = self.tick_scales.borrow_mut().take().unwrap_or_default();
        let faces = read?.0;
        if charts.len() != regions.len() || scales.len() != regions.len() {
            return Err(TowerError::Refused("a read of the charts and the lane powers by stage that did not return one of each a region"));
        }
        Ok((faces, charts, scales))
    }

    /// [measurement; part P2] The faces and the carry circles' gates from the same pass: every tick's gate and leak reads are summed on the card
    /// over the open sites (`field_carry_gates_read`), so no face and no other read changes.
    fn read_faces_gated(&mut self, field: &Constitution, regions: &[Region]) -> Result<(Vec<Vec<Option<TowerFace>>>, CarryGates)> {
        let c = field.declaration.carry;
        *self.carry_gates.borrow_mut() = (c > 0).then(|| vec![0u128; 2 * c + 1]);
        let read = self.run(field, regions, false, false, None);
        let sum = self.carry_gates.borrow_mut().take();
        let faces = read?.0;
        let mut gates = CarryGates::new(c);
        if let Some(sum) = sum {
            gates.modulus = sum[..c].to_vec();
            gates.friction = sum[c..2 * c].iter().map(|&v| v as u64).collect();
            gates.reads = sum[2 * c] as u64;
        }
        Ok((faces, gates))
    }

    fn read_logits(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<ReadLogits>> {
        let (_, logits, _, _, echo) = self.run(field, regions, false, true, None)?;
        Ok(logits.into_iter().zip(echo).map(|(logits, echo)| ReadLogits { logits, echo }).collect())
    }

    fn read_landmarks(&mut self, field: &Constitution, region: &Region, question: usize, sites: &[usize], count: usize) -> Result<Vec<Vec<(usize, u64)>>> {
        if question > region.classes.len() {
            return Err(TowerError::Refused("a landmark site outside its region"));
        }
        let rows = self.run(field, std::slice::from_ref(region), false, false, Some(sites))?.3;
        Ok(landmarks_of(&rows, question, count))
    }

    fn switch_rows(&mut self, field: &Constitution, _regions: &[Region]) -> holonics_engine::field::Result<Vec<holonics_engine::field::fovea::SwitchRow>> {
        let rows = std::mem::take(&mut *self.switch_rows_out.borrow_mut());
        if field.fovea.as_ref().is_some_and(|f| !f.gain.is_empty()) || rows.is_empty() {
            return Ok(rows);
        }
        Err(TowerError::Refused("act rows kept for a field whose key carries no gain"))
    }
    fn met_pairs(&self) -> Option<u128> {
        Some(self.times.pairs)
    }

    fn counters(&self) -> Option<RealizationCounters> {
        let t = self.times;
        Some(RealizationCounters { reads: t.reads, returns: t.returns, pairs: t.pairs, batches: t.batches, peak_store: t.peak_store })
    }

    fn read_row_currents(&mut self, field: &Constitution, regions: &[Region], questions: &[usize], returning: bool) -> Result<Vec<Vec<RowCurrent>>> {
        if regions.len() != questions.len() {
            return Err(TowerError::Refused("a held read's answer starts that are not one a region"));
        }
        *self.row_questions.borrow_mut() = Some(questions.to_vec());
        *self.row_out.borrow_mut() = vec![Vec::new(); regions.len()];
        let read = self.run(field, regions, returning, true, None);
        *self.row_questions.borrow_mut() = None;
        *self.row_cov.borrow_mut() = None;
        read?;
        Ok(std::mem::take(&mut *self.row_out.borrow_mut()))
    }

    fn read_covector_shares(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<[u128; 2]>> {
        *self.covector_shares.borrow_mut() = Some(vec![0i128; 2 * field.declaration.heads]);
        let read = self.run(field, regions, true, false, None);
        let total = self.covector_shares.borrow_mut().take().unwrap_or_default();
        read?;
        Ok(total.chunks_exact(2).map(|c| [c[0] as u128, c[1] as u128]).collect())
    }

    fn read_ticks(&mut self, field: &Constitution, regions: &[Region]) -> Result<Vec<Vec<TickRead>>> {
        // Every tick is kept where a logits read keeps them; its reads are fetched after the forward.
        *self.tick_reads.borrow_mut() = Some(Vec::new());
        let read = self.run(field, regions, false, true, None);
        let out = self.tick_reads.borrow_mut().take().unwrap_or_default();
        read?;
        Ok(out)
    }

    fn read_blank_clocks(&mut self, field: &Constitution, region: &Region, sites: &[usize]) -> Result<Vec<BlankClocks>> {
        *self.clock_sites.borrow_mut() = Some(sites.to_vec());
        self.clock_out.borrow_mut().clear();
        let read = self.run(field, std::slice::from_ref(region), false, true, None);
        *self.clock_sites.borrow_mut() = None;
        read?;
        Ok(std::mem::take(&mut *self.clock_out.borrow_mut()))
    }

    fn read_near_offsets(&mut self, field: &Constitution, region: &Region, sites: &[usize]) -> Result<Vec<NearOffsets>> {
        // Every tick is kept where a logits read keeps them, and the named rows are fetched after the forward.
        *self.near_sites.borrow_mut() = Some(sites.to_vec());
        self.near_out.borrow_mut().clear();
        let read = self.run(field, std::slice::from_ref(region), false, true, None);
        *self.near_sites.borrow_mut() = None;
        let logits = read?.1;
        let mut out = std::mem::take(&mut *self.near_out.borrow_mut());
        for (near, &i) in out.iter_mut().zip(sites) {
            near.logits = logits.first().and_then(|r| r.get(i).cloned()).flatten();
        }
        Ok(out)
    }

    fn read_row_shares(&mut self, field: &Constitution, regions: &[Region], questions: &[usize]) -> Result<Vec<HeldRows>> {
        if regions.len() != questions.len() {
            return Err(TowerError::Refused("a held read's answer starts that are not one a region"));
        }
        // The shares of every tick are kept (a logits read keeps them), and read once each by `field_held_rows`.
        *self.held_questions.borrow_mut() = Some(questions.to_vec());
        self.held_cells.borrow_mut().clear();
        let read = self.run(field, regions, false, true, None);
        *self.held_questions.borrow_mut() = None;
        read?;
        let cells = std::mem::take(&mut *self.held_cells.borrow_mut());
        let (heads, ticks) = (field.declaration.heads, field.declaration.ticks);
        let cells = if cells.is_empty() { vec![0i128; ticks * heads * 9] } else { cells };
        Ok(cells
            .chunks_exact(9)
            .map(|c| HeldRows { rows: c[0] as u64, question: c[1] as u128, soft_near: c[2] as u128, other: c[3] as u128, question_current: c[4], question_far: c[5] as u128, far_effective: c[6] as u128, far_rows: c[7] as u64, near_definite: c[8] as u128 })
            .collect())
    }

}

/// Each kept site's still heads' rows: the met sources with their weights, and the row's mass.
pub(crate) type Rows = Vec<Vec<(Vec<(u32, u64)>, u64)>>;
