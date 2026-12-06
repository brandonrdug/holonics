//! Level 0 on the card: the site stores held on the card, a section run by `level_section` (one warp a stream, the block's warps one
//! walker), and the walkers merged into the level's exponents as their mean. The level's decisions (founding, rest) are the
//! law crate's (`holonics_hnn::level::Level::decide`); the card empties the dead contacts' sites with `purge`.

use crate::driver::{Buffer, Card, Module, Result};
use holonics_hnn::boundary::open_sites;
use holonics_hnn::level::{navigators_read, place_of, slot_width, slot_words, Level, BUCKETS, DELAYS, DIGITS, LAGS, LEAK_POWERS, NAVS, REACH};
use holonics_hnn::upper::{DIGITS1, RINGS1};
use holonics_hnn::word;

/// A place's input word (`level_section`'s `in`): the unit in its low octet, `START` where a passage starts and the units behind are
/// forgotten, `NONE` where no unit stands (a stream shorter than the section).
pub const START: u16 = 1 << u8::BITS;
pub const NONE: u16 = 1 << (u16::BITS - 1);
pub const MAXC: usize = 64;
/// Bytes of a stream's delay rings, closure, names and intent on the card (the kernel's `Delays`: fourteen 8-byte words, six 4-byte
/// counts, the units and their charges).
const DELAY_BYTES: usize = 14 * 8 + 6 * 4 + 2 * DELAYS;
const DELAY_WORDS: usize = DELAY_BYTES / 4;
/// Bytes of a warp's navigators in the dynamic shared memory after the delay rings: the bank's `NAV_WORDS` words a navigator, then
/// the unit each stands on.
const NAV_BYTES: usize = NAVS * (3 + 1) * 4;
/// Level 1's contacts a section holds, and its exponents.
pub const MAXC1: usize = 4;
pub const NW1: usize = MAXC1 * DIGITS1 * BUCKETS;

#[repr(C)]
#[derive(Clone, Copy)]
struct Tables1 {
    t: [u64; 5],
    f: [u64; 3],
    room: u32,
    by_futures: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Contacts1 {
    uid: [u32; MAXC1],
    order: [u32; MAXC1],
    seed: [u64; MAXC1],
    n: u32,
}
pub const NW: usize = MAXC * DIGITS * BUCKETS;
/// The exponents a section carries: the contacts', then the face's own by ring and reach (`Level::face_w`).
pub const NWF: usize = NW + DIGITS * REACH;

/// The collision's constants as the kernel reads them (`level.cu` `Leak`): `ln 2` and the leak's powers in `2^-64`, and whether
/// the level's step is the collision.
#[repr(C)]
#[derive(Clone, Copy)]
struct KLeak {
    ln2: u64,
    pow: [u64; LEAK_POWERS],
    on: u32,
    pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Tables {
    t: [u64; 3],
    room: [u32; 3],
}

/// A row's own charge as the kernels read it (`level.cu` `Cycle`): each stream's sites of the row it reads, `2^room` a ring.
#[repr(C)]
#[derive(Clone, Copy)]
struct Cycle {
    t: [u64; 3],
    room: u32,
    on: u32,
    owed: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Contacts {
    uid: [u32; MAXC],
    mask: [u32; MAXC],
    seed: [u64; MAXC],
    standing: [u32; MAXC],
    n: u32,
    reach: u32,
    refi: [u32; MAXC],
    gain: u32,
    transport: u32,
    /// The navigators the level's contacts read, each once (`navigators_read`), 0 for an empty place; and each contact's
    /// navigators as places in it, one more, an octet apart (0: none).
    navs: [u32; NAVS],
    nslot: [u32; MAXC],
    /// A trial's saving measured on the whole section (the arena's evidence), not its second half.
    whole: u32,
    /// The parent's opening mass on each ring, on `2^-16`, 0 for the uniform opening (`Level::parent_g`), and whether it is
    /// stepped by the face's code (`Level::parent_learn`).
    popen: [u32; DIGITS],
    plearn: u32,
    pcount: u32,
    /// A site's claim at contention faded by its idle laps (`Level::fade`): on, the lap each deposit stamps (mod 256), and the fade
    /// over `n` laps on `2^-16` (`site_fades`).
    fade: u32,
    lap: u32,
    fades: [u32; 256],
    /// A section that learns with no deposit (`CardLevel::nodep`; the still read's sections, `Level::still`).
    nodep: u32,
    /// The face's exponent by reach stepped on its logarithm (`Level::log_face`).
    logface: u32,
    /// Founding's credit shared by a place's reading tips (`Level::group`).
    group: u32,
}

crate::arg!(Tables, Tables1, KLeak, Cycle);

impl Default for Contacts {
    fn default() -> Self {
        Contacts { uid: [0; MAXC], mask: [0; MAXC], seed: [0; MAXC], standing: [0; MAXC], n: 0, reach: 0, refi: [255; MAXC], gain: 0, transport: 0, navs: [0; NAVS], nslot: [0; MAXC], whole: 0, popen: [0; DIGITS], plearn: 0, pcount: 0, fade: 0, lap: 0, fades: [0; 256], nodep: 0, logface: 0, group: 0 }
    }
}

/// The field's words a place (kernel `FIELD_WORDS`): each ring's code, each ring's expected code, the deepest contact with a site on
/// the first ring, and the contacts with one there, two words of bits; then by ring the tension (the holders' push that cancels in
/// their sum), the flow (the code the arrived unit sheds after one deposit of it at every holder) and the loudness (the deepest
/// holder's count); then the two contacts whose push the others cancel most, each with its share.
pub const FIELD_WORDS: usize = 22;

/// A probe's reading, place by place (`CardLevel::probe`).
pub struct Probe {
    pub code: Vec<i32>,
    pub foreign: Vec<u64>,
    pub reach: Vec<u8>,
    pub field: Vec<i32>,
    /// Where asked (`CardLevel::probe_motion`), `MOTION_WORDS` a place: each contact's site on the first ring (-1 where it holds
    /// none), then each contact's own flow over the three rings (the code the arrived unit sheds when that contact alone takes one
    /// deposit of it, `2^-16` of a bit).
    pub motion: Vec<i32>,
}

/// The motion's words a place (`Probe::motion`): a site and a flow for each of the level's contacts.
pub const MOTION_WORDS: usize = 2 * MAXC;

/// The card's side of a level: its stores, its streams' units behind, and the buffers a section reads and writes.
pub struct CardLevel<'c> {
    pub card: &'c Card,
    module: Module,
    pub sites: Vec<Buffer<u32>>,
    pub rooms: [u32; 3],
    /// Level 1's stores, a ring each, and their room.
    pub sites1: Vec<Buffer<u32>>,
    pub room1: u32,
    /// Level 1's future stores (the next particle's first octet, on rings 5, 7, 9), keyed by spelling.
    pub futures: Vec<Buffer<u32>>,
    octet_of: Buffer<u8>,
    pub blocks: u32,
    pub warps: u32,
    /// The next sections learn with no deposit (the still read's, `Level::still`).
    pub nodep: bool,
    /// The row's own charge (`set_cycle`): every stream's sites of the row it reads, charged where a read does not deposit.
    cycle: Option<(Vec<Buffer<u32>>, u32)>,
    /// The writer releases by the balance owed at the row's site, not at its clocks' phases (`level.cu` `Cycle::owed`).
    pub owed: bool,
    pub places: u32,
    hist: Buffer<u32>,
    delays: Buffer<u32>,
    input: Buffer<u16>,
    code: Buffer<i32>,
    contacts: Buffer<u64>,
    w0: Buffer<i32>,
    h0: Buffer<u64>,
    out_w: Buffer<i32>,
    out_h: Buffer<u64>,
    out_save: Buffer<i64>,
    out_loo: Buffer<i64>,
    lg: Buffer<u64>,
    ex: Buffer<u64>,
    open2: Buffer<u16>,
    dead: Buffer<u32>,
    /// The census as the section's foundings move it: by contact id, the slots gained less the slots displaced since it was last
    /// read (`census_moved`), and the census at that read (`census_base`, by id; `None` until a sweep has read it).
    census_delta: Buffer<i32>,
    census_base: Option<Vec<i64>>,
    contacts1: Buffer<u64>,
    w10: Buffer<i32>,
    g10: Buffer<u64>,
    out_w1: Buffer<i32>,
    out_g1: Buffer<u64>,
    out_news1: Buffer<i64>,
    /// Level 1's code of the particles that closed in the last section, summed in `2^-16` of a bit, and their count.
    pub news1: (i64, u64),
    out_trace: Buffer<u32>,
    out_flow: Buffer<u64>,
    out_cycles: Buffer<u64>,
    /// Each exponent's charge as put and as each block leaves it (where the step is the collision).
    p0: Buffer<i64>,
    out_p: Buffer<i64>,
    /// Each block's covector by the logarithm of the parent's opening mass and its square, a ring each.
    out_gp: Buffer<i64>,
    /// Where set, the next section's stores as put and as each block leaves them are written here (a ruler's read: the excess
    /// heat of the formal thread's record of December 6, §3b, `tools/excess_heat.py`).
    pub dump: Option<String>,
    /// The warps' clock cycles by phase since last emptied: keys, lookups, the face and its steps, deposits, the rest of a place.
    pub cycles: [u64; 5],
    /// The stores' turnover since last emptied: the sites halved at their fill and the sites displaced by a new one (level 0).
    pub turn: [u64; 2],
    /// The activity of the sections since it was last emptied, a histogram a ring: the places by their reach, then by how many
    /// standing contacts hold them (`TRACE_W` words, as the kernel lays them out).
    pub trace: Vec<u64>,
}

/// The activity histograms' width: a ring's reaches, then a ring's counts of holding contacts (0 to `MAXC`).
pub const TRACE_W: usize = DIGITS * REACH + DIGITS * (MAXC + 1) + LANDMARKS;
/// The trace's last words: the tension each unit left behind in the section, the news in whole bits of the four places after it
/// (the landmarks a navigator is drawn at).
pub const LANDMARKS: usize = u8::MAX as usize + 1;

impl<'c> CardLevel<'c> {
    /// Stores of `2^rooms[k]` slots on the card, and `blocks` walkers of `warps` streams reading `places` units a section.
    pub fn new(card: &'c Card, rooms: [u32; 3], blocks: u32, warps: u32, places: u32) -> Result<CardLevel<'c>> {
        let room1 = rooms.iter().copied().min().unwrap_or(20).saturating_sub(2);
        Self::with_room1(card, rooms, room1, blocks, warps, places)
    }

    /// As `new`, level 1's stores and its future stores at `room1`: a level whose level 1 holds no contact and names no futures
    /// gives them a token room, and the card keeps the 6 GB they would take at rooms of 2^25.
    pub fn with_room1(card: &'c Card, rooms: [u32; 3], room1: u32, blocks: u32, warps: u32, places: u32) -> Result<CardLevel<'c>> {
        let module = Module::load(include_bytes!(concat!(env!("OUT_DIR"), "/level.ptx")))?;
        let sites = (0..3).map(|k| Buffer::zeroed(slot_words(k) << rooms[k])).collect::<Result<Vec<_>>>()?;
        let streams = (blocks * warps) as usize;
        let sites1 = (0..DIGITS1).map(|j| Buffer::zeroed(slot_width(RINGS1[j] as usize) << room1)).collect::<Result<Vec<_>>>()?;
        let open2: Vec<u16> = (0..5u8).flat_map(|a| (0..7u8).map(move |b| open_sites(2, &[a, b]))).collect();
        let empty = vec![0x00FF_FFFFu32; streams * LAGS];
        Ok(CardLevel {
            card,
            module,
            sites,
            rooms,
            sites1,
            room1,
            futures: (0..3).map(|k| Buffer::zeroed(slot_words(k) << room1)).collect::<Result<Vec<_>>>()?,
            octet_of: Buffer::from(
                &(0..315u32)
                    .map(|i| holonics_hnn::boundary::octet([(i / 63) as u8, (i / 9 % 7) as u8, (i % 9) as u8]).unwrap_or(255))
                    .collect::<Vec<u8>>(),
            )?,
            blocks,
            warps,
            places,
            hist: Buffer::from(&empty)?,
            delays: Buffer::zeroed(streams * DELAY_WORDS)?,
            input: Buffer::zeroed(streams * places as usize)?,
            code: Buffer::zeroed(streams * places as usize)?,
            contacts: Buffer::zeroed(core::mem::size_of::<Contacts>().div_ceil(8))?,
            w0: Buffer::zeroed(NWF)?,
            h0: Buffer::zeroed(NWF)?,
            out_w: Buffer::zeroed(blocks as usize * NWF)?,
            out_h: Buffer::zeroed(blocks as usize * NWF)?,
            out_save: Buffer::zeroed(blocks as usize * MAXC)?,
            out_loo: Buffer::zeroed(blocks as usize * MAXC)?,
            lg: Buffer::from(&word::lg_table())?,
            ex: Buffer::from(&word::ex_table())?,
            open2: Buffer::from(&open2)?,
            dead: Buffer::zeroed(1 << 11)?,
            census_delta: Buffer::zeroed(usize::from(u16::MAX) + 1)?,
            census_base: None,
            contacts1: Buffer::zeroed(core::mem::size_of::<Contacts1>().div_ceil(8))?,
            w10: Buffer::zeroed(NW1)?,
            g10: Buffer::zeroed(NW1)?,
            out_w1: Buffer::zeroed(blocks as usize * NW1)?,
            out_g1: Buffer::zeroed(blocks as usize * NW1)?,
            out_news1: Buffer::zeroed(blocks as usize * 2)?,
            news1: (0, 0),
            out_trace: Buffer::zeroed(blocks as usize * TRACE_W)?,
            out_flow: Buffer::zeroed(blocks as usize * 7)?,
            out_cycles: Buffer::zeroed(blocks as usize * 5)?,
            p0: Buffer::zeroed(NWF)?,
            out_p: Buffer::zeroed(blocks as usize * NWF)?,
            out_gp: Buffer::zeroed(blocks as usize * 5 * DIGITS)?,
            dump: None,
            cycles: [0; 5],
            turn: [0; 2],
            nodep: false,
            cycle: None,
            owed: false,
            trace: vec![0; TRACE_W],
        })
    }

    pub fn streams(&self) -> usize {
        (self.blocks * self.warps) as usize
    }

    /// The reads that do not deposit (the held rows, the field's probe, a prompt and her writes) charge the row's own sites, `2^room`
    /// a ring for each stream, added to the stores' counts where they are read and released where a row starts (`level.cu` `Cycle`):
    /// the deposit a learning read makes at every place, held for the row's cycle. `room` 0 reads the stores alone.
    pub fn set_cycle(&mut self, room: u32) -> Result<()> {
        let streams = self.streams();
        self.cycle = if room == 0 {
            None
        } else {
            Some(((0..3).map(|k| Buffer::zeroed(streams * (slot_words(k) << room))).collect::<Result<Vec<_>>>()?, room))
        };
        Ok(())
    }

    fn cycle_arg(&self) -> Cycle {
        match &self.cycle {
            Some((t, room)) => Cycle { t: [t[0].ptr, t[1].ptr, t[2].ptr], room: *room, on: 1, owed: u32::from(self.owed) },
            None => Cycle { t: [0; 3], room: 0, on: 0, owed: u32::from(self.owed) },
        }
    }

    /// Every stream's units behind and its delay rings, to be put back after a read that borrows the streams.
    pub fn save_hist(&self) -> Result<(Vec<u32>, Vec<u32>)> {
        Ok((self.hist.all()?, self.delays.all()?))
    }

    pub fn load_hist(&self, h: &(Vec<u32>, Vec<u32>)) -> Result<()> {
        self.hist.put(0, &h.0)?;
        self.delays.put(0, &h.1)
    }

    /// A probe of `input` with no deposit (`level_probe`): every place's code at the writer's face in `2^-16` of a bit, its face's
    /// mass on the octets that are no text in `2^-48`, its reach on the first ring and its field. The streams' units behind are put
    /// back.
    pub fn probe(&mut self, level: &Level, input: &[u16]) -> Result<Probe> {
        self.probe_motion(level, input, false)
    }

    /// A probe as `probe`, with the motion where `motion` (each contact's site on the first ring and its own flow, `Probe::motion`).
    pub fn probe_motion(&mut self, level: &Level, input: &[u16], motion: bool) -> Result<Probe> {
        assert_eq!(input.len(), self.streams() * self.places as usize);
        self.upload(level)?;
        let saved = self.save_hist()?;
        self.input.put(0, input)?;
        let n = self.streams() * self.places as usize;
        let foreign: Buffer<u64> = Buffer::zeroed(n)?;
        let reach: Buffer<u8> = Buffer::zeroed(n)?;
        let field: Buffer<i32> = Buffer::zeroed(n * FIELD_WORDS)?;
        let mo: Option<Buffer<i32>> = if motion { Some(Buffer::zeroed(n * MOTION_WORDS)?) } else { None };
        let mo_ptr: u64 = mo.as_ref().map_or(0, |b| b.ptr);
        let tables = Tables { t: [self.sites[0].ptr, self.sites[1].ptr, self.sites[2].ptr], room: self.rooms };
        let cyc = self.cycle_arg();
        let k = self.module.kernel("level_probe")?;
        let shared = self.warps * (DELAY_BYTES + NAV_BYTES) as u32;
        k.allow_shared(shared)?;
        k.launch(
            self.blocks,
            32 * self.warps,
            shared,
            &[
                &self.input.ptr,
                &self.places,
                &self.hist.ptr,
                &self.delays.ptr,
                &tables,
                &self.contacts.ptr,
                &self.w0.ptr,
                &self.lg.ptr,
                &self.ex.ptr,
                &self.open2.ptr,
                &self.octet_of.ptr,
                &self.code.ptr,
                &foreign.ptr,
                &reach.ptr,
                &field.ptr,
                &mo_ptr,
                &cyc,
            ],
        )?;
        self.card.sync()?;
        let motion = mo.map(|b| b.all()).transpose()?.unwrap_or_default();
        let out = Probe { code: self.code.all()?, foreign: foreign.all()?, reach: reach.all()?, field: field.all()?, motion };
        self.load_hist(&saved)?;
        Ok(out)
    }

    /// Each stream continued `n` units from the units behind it, with the standing face run forward (`level_release`), each digit
    /// released at its clock's phase (`holonics_hnn::level::Clocks`).
    pub fn release(&mut self, level: &Level, n: u32) -> Result<Vec<u8>> {
        Ok(self.release_coded(level, n, false)?.0)
    }

    /// `release`, and where `coded`, at every released place and ring the code of her release and of her face's most held digit at
    /// her own face (`2^-16` of a bit), two words a ring.
    pub fn release_coded(&mut self, level: &Level, n: u32, coded: bool) -> Result<(Vec<u8>, Vec<i32>)> {
        self.upload(level)?;
        let octet_of: Vec<u8> = (0..315u32)
            .map(|i| holonics_hnn::boundary::octet([(i / 63) as u8, (i / 9 % 7) as u8, (i % 9) as u8]).unwrap_or(255))
            .collect();
        let oo = Buffer::from(&octet_of)?;
        let out: Buffer<u8> = Buffer::zeroed(self.streams() * n as usize)?;
        let picks: Option<Buffer<i32>> = if coded { Some(Buffer::zeroed(self.streams() * n as usize * DIGITS * 2)?) } else { None };
        let pick_ptr: u64 = picks.as_ref().map_or(0, |b| b.ptr);
        let tables = Tables { t: [self.sites[0].ptr, self.sites[1].ptr, self.sites[2].ptr], room: self.rooms };
        let cyc = self.cycle_arg();
        let k = self.module.kernel("level_release")?;
        let shared = self.warps * (DELAY_BYTES + NAV_BYTES) as u32;
        k.allow_shared(shared)?;
        let t1 = self.tables1(level.upper.by_futures);
        k.launch(
            self.blocks,
            32 * self.warps,
            shared,
            &[
                &self.hist.ptr,
                &self.delays.ptr,
                &tables,
                &self.contacts.ptr,
                &self.w0.ptr,
                &self.lg.ptr,
                &self.ex.ptr,
                &self.open2.ptr,
                &oo.ptr,
                &n,
                &out.ptr,
                &t1,
                &self.contacts1.ptr,
                &self.w10.ptr,
                &self.g10.ptr,
                &cyc,
                &pick_ptr,
            ],
        )?;
        self.card.sync()?;
        Ok((out.all()?, picks.map(|b| b.all()).transpose()?.unwrap_or_default()))
    }

    /// One section: `input` holds `places` units for each stream in turn (see `level_section`). Returns each place's news, in
    /// `2^-16` of a bit. Where `learn`, the walkers' exponents are merged into `level` and the trials' and standing rings'
    /// savings are added to theirs.
    pub fn section(&mut self, level: &mut Level, input: &[u16], learn: bool) -> Result<Vec<i32>> {
        assert_eq!(input.len(), self.streams() * self.places as usize);
        assert!(level.contacts.len() <= MAXC, "more contacts than a section holds");
        // where the step is the collision, every store opens and leaks to the section's end before it is put (`Level::open_section`)
        level.open_section(u64::from(self.places));
        let (_w0, h0, p0) = self.upload(level)?;
        let kleak = KLeak { ln2: level.leak.ln2, pow: level.leak.pow, on: u32::from(level.fuse), pad: 0 };
        self.input.put(0, input)?;
        let tables = Tables {
            t: [self.sites[0].ptr, self.sites[1].ptr, self.sites[2].ptr],
            room: self.rooms,
        };
        let cyc = self.cycle_arg();
        let k = self.module.kernel("level_section")?;
        // the warps' delay rings and navigator banks, then the block's charge on each exponent
        let shared = self.warps * (DELAY_BYTES + NAV_BYTES + MAXC * 4) as u32 + (NWF * 8) as u32;
        k.allow_shared(shared)?;
        // the kernel's arguments in its order: in, places, hist, delays, Tables, contacts, w0, h0, out_w, out_h, out_save, out_loo, code,
        // LG, EX, open2, learn
        k.launch(
            self.blocks,
            32 * self.warps,
            shared,
            &[
                &self.input.ptr,
                &self.places,
                &self.hist.ptr,
                &self.delays.ptr,
                &tables,
                &self.contacts.ptr,
                &self.w0.ptr,
                &self.h0.ptr,
                &self.out_w.ptr,
                &self.out_h.ptr,
                &self.out_save.ptr,
                &self.out_loo.ptr,
                &self.code.ptr,
                &self.lg.ptr,
                &self.ex.ptr,
                &self.open2.ptr,
                &u32::from(learn),
                &self.tables1(level.upper.by_futures),
                &self.contacts1.ptr,
                &self.w10.ptr,
                &self.g10.ptr,
                &self.out_w1.ptr,
                &self.out_g1.ptr,
                &self.out_news1.ptr,
                &self.octet_of.ptr,
                &self.out_trace.ptr,
                &self.out_flow.ptr,
                &self.out_cycles.ptr,
                &self.census_delta.ptr,
                &self.p0.ptr,
                &self.out_p.ptr,
                &kleak,
                &self.out_gp.ptr,
                &cyc,
            ],
        )?;
        self.card.sync()?;
        let code = self.code.all()?;
        let ot = self.out_trace.all()?;
        let of = self.out_flow.all()?;
        let oc = self.out_cycles.all()?;
        for (i, c) in self.cycles.iter_mut().enumerate() {
            *c += (0..self.blocks as usize).map(|b| oc[b * 5 + i]).sum::<u64>();
        }
        for (i, f) in level.flow.iter_mut().enumerate() {
            *f += (0..self.blocks as usize).map(|b| of[b * 7 + i]).sum::<u64>();
        }
        for (i, t) in self.turn.iter_mut().enumerate() {
            *t += (0..self.blocks as usize).map(|b| of[b * 7 + 5 + i]).sum::<u64>();
        }
        for (i, t) in self.trace.iter_mut().enumerate() {
            *t += (0..self.blocks as usize).map(|b| u64::from(ot[b * TRACE_W + i])).sum::<u64>();
        }
        if learn {
            let ow = self.out_w.all()?;
            let oh = self.out_h.all()?;
            let os = self.out_save.all()?;
            // the opening's mass: the blocks' covectors and squares summed, then its step at the section's end
            let ogp = self.out_gp.all()?;
            for k in 0..DIGITS {
                for blk in 0..self.blocks as usize {
                    let at = blk * 5 * DIGITS;
                    level.g_sum[k] += ogp[at + k];
                    level.g_sq[k] = level.g_sq[k].wrapping_add(ogp[at + DIGITS + k] as u64);
                    for i in 0..3 {
                        level.gc[k][i] += ogp[at + (2 + i) * DIGITS + k] as u64;
                    }
                }
            }
            level.close_section(u64::from(self.places));
            let ol = self.out_loo.all()?;
            let op = self.out_p.all()?;
            let nb = self.blocks as usize;
            // the ruler's dump: blocks, exponents, each contact's id, then the stores as put and as each block left them
            if let Some(path) = self.dump.take() {
                let mut b: Vec<u8> = Vec::new();
                for v in [nb as u64, NWF as u64, MAXC as u64] {
                    b.extend_from_slice(&v.to_le_bytes());
                }
                for i in 0..MAXC {
                    b.extend_from_slice(&u64::from(level.contacts.get(i).map_or(0, |c| c.uid)).to_le_bytes());
                }
                h0.iter().for_each(|v| b.extend_from_slice(&v.to_le_bytes()));
                p0.iter().for_each(|v| b.extend_from_slice(&v.to_le_bytes()));
                oh.iter().for_each(|v| b.extend_from_slice(&v.to_le_bytes()));
                op.iter().for_each(|v| b.extend_from_slice(&v.to_le_bytes()));
                std::fs::write(path, b).map_err(|e| crate::driver::Fault { call: "write the heat dump", name: e.to_string() })?;
            }
            let cap = i128::from(level.leak.cap);
            // [definition] Where the step is the collision (`Level::fuse`; the formal thread's record of December 6, §3 and §3a, Lean
            // `fused_blocks_are_one_walker`), the blocks' readings are fluxes into one store and add: every block began from the
            // start `(G_0, P_0)` leaked to the section's end, so the store keeps `G = sum_b G_b - (B - 1) G_0` and
            // `P = sum_b P_b - (B - 1) P_0`, the start counted once, and its place is `P / G`; a mass past the bound is cut to it
            // with its charge scaled alike.
            let fuse = |j: usize| -> (i32, u64, i64) {
                let less = (nb as i128 - 1) * i128::from(h0[j]);
                let mut g: i128 = (0..nb).map(|b| i128::from(oh[b * NWF + j])).sum::<i128>() - less;
                let mut p: i128 = (0..nb).map(|b| i128::from(op[b * NWF + j])).sum::<i128>() - (nb as i128 - 1) * i128::from(p0[j]);
                if g > cap {
                    p = p * cap / g;
                    g = cap;
                }
                let (g, p) = (g.max(1) as u64, p as i64);
                (place_of(p, g), g, p)
            };
            for (i, c) in level.contacts.iter_mut().enumerate() {
                for k in 0..DIGITS {
                    for b in 0..BUCKETS {
                        let j = (i * DIGITS + k) * BUCKETS + b;
                        // the running squares, the step's own scale, merged as their mean (all began at h0)
                        let blocks = i128::from(self.blocks);
                        if level.fuse {
                            (c.w[k][b], c.g2[k][b], c.wp[k][b]) = fuse(j);
                        } else {
                            let (mut ws, mut gs) = (0i128, 0i128);
                            for blk in 0..nb {
                                ws += i128::from(ow[blk * NWF + j]);
                                gs += i128::from(oh[blk * NWF + j]);
                            }
                            c.g2[k][b] = (gs / blocks) as u64;
                            c.w[k][b] = (ws / blocks) as i32;
                        }
                    }
                }
                for blk in 0..nb {
                    c.save += os[blk * MAXC + i];
                    c.loo += ol[blk * MAXC + i];
                }
            }
            // the face's own exponents, merged as the contacts' are
            for k in 0..DIGITS {
                for r in 0..REACH {
                    let j = NW + k * REACH + r;
                    let blocks = i128::from(self.blocks);
                    if level.fuse {
                        (level.face_w[k][r], level.face_g2[k][r], level.face_p[k][r]) = fuse(j);
                    } else {
                        let (ws, gs) =
                            (0..nb).fold((0i128, 0i128), |(a, g), blk| (a + i128::from(ow[blk * NWF + j]), g + i128::from(oh[blk * NWF + j])));
                        level.face_g2[k][r] = (gs / blocks) as u64;
                        level.face_w[k][r] = (ws / blocks) as i32;
                    }
                }
            }
            // the face's gauge, on the merged exponents (`Level::fix_gauge`)
            if level.log_face {
                level.fix_gauge();
            }
            let ow1 = self.out_w1.all()?;
            let og1 = self.out_g1.all()?;
            let blocks = i128::from(self.blocks);
            for (i, c) in level.upper.contacts.iter_mut().enumerate() {
                for j in 0..DIGITS1 {
                    for b in 0..BUCKETS {
                        let x = (i * DIGITS1 + j) * BUCKETS + b;
                        let (ws, gs) = (0..self.blocks as usize).fold((0i128, 0i128), |(a, g), blk| {
                            (a + i128::from(ow1[blk * NW1 + x]), g + i128::from(og1[blk * NW1 + x]))
                        });
                        c.w[j][b] = (ws / blocks) as i32;
                        c.g2[j][b] = (gs / blocks) as u64;
                    }
                }
            }
        }
        let on = self.out_news1.all()?;
        self.news1 = (0..self.blocks as usize).fold((0, 0), |(s, n), blk| (s + on[blk * 2], n + on[blk * 2 + 1] as u64));
        Ok(code)
    }

    /// The level's contacts and exponents put on the card; returns the exponents, their squares (or masses) and charges as put.
    fn upload(&self, level: &Level) -> Result<(Vec<i32>, Vec<u64>, Vec<i64>)> {
        let mut cs = Contacts::default();
        let mut w0 = vec![0i32; NWF];
        let mut h0 = vec![0u64; NWF];
        let mut p0 = vec![0i64; NWF];
        for k in 0..DIGITS {
            for r in 0..REACH {
                w0[NW + k * REACH + r] = level.face_w[k][r];
                h0[NW + k * REACH + r] = level.face_g2[k][r];
                p0[NW + k * REACH + r] = level.face_p[k][r];
            }
        }
        // the navigators the contacts read, each once: the card's bank, a lane each
        let bank = navigators_read(&level.contacts);
        assert!(bank.len() <= NAVS, "the level reads {} navigators, past the card's bank of {NAVS}", bank.len());
        for (j, n) in bank.iter().enumerate() {
            cs.navs[j] = n.code();
        }
        for (i, c) in level.contacts.iter().enumerate() {
            cs.uid[i] = u32::from(c.uid);
            cs.mask[i] = c.mask;
            cs.seed[i] = c.seed;
            cs.standing[i] = u32::from(c.standing);
            if c.mask & holonics_hnn::level::NAV != 0 {
                let place = |n: &holonics_hnn::level::Navigator| bank.iter().position(|b| b == n).map_or(0, |p| p as u32 + 1);
                cs.nslot[i] = place(&c.nav) | c.nav2.map_or(0, |n| place(&n) << u8::BITS);
            }
            for k in 0..DIGITS {
                for b in 0..BUCKETS {
                    w0[(i * DIGITS + k) * BUCKETS + b] = c.w[k][b];
                    h0[(i * DIGITS + k) * BUCKETS + b] = c.g2[k][b];
                    p0[(i * DIGITS + k) * BUCKETS + b] = c.wp[k][b];
                }
            }
        }
        cs.n = level.contacts.len() as u32;
        cs.reach = if !level.by_reach { 0 } else if level.face_alone { 2 } else { 1 };
        cs.gain = u32::from(level.by_gain);
        cs.transport = u32::from(level.transport);
        cs.whole = u32::from(level.arena);
        if level.parent_open {
            for k in 0..DIGITS {
                cs.popen[k] = u32::try_from(level.parent_g[k]).unwrap_or(u32::MAX);
            }
        }
        cs.plearn = u32::from(level.parent_open && level.parent_learn);
        cs.pcount = u32::from(level.parent_open && level.parent_counts);
        cs.nodep = u32::from(self.nodep);
        cs.logface = u32::from(level.log_face);
        cs.group = u32::from(level.group);
        if level.fade {
            cs.fade = 1;
            cs.lap = level.lap & u32::from(u8::MAX);
            for (f, &v) in cs.fades.iter_mut().zip(&level.fades) {
                *f = u32::try_from(v).unwrap_or(u32::MAX);
            }
        }
        if level.by_gain || level.transport || level.parent_open || level.group {
            for (i, r) in level.references().into_iter().enumerate() {
                cs.refi[i] = r.map_or(255, |j| j as u32);
            }
        }
        let mut words = vec![0u64; self.contacts.len];
        // SAFETY of the copy: `Contacts` is plain integers laid out as the kernel's struct; the buffer is whole in 8-byte words.
        let bytes: &[u8] = unsafe_bytes(&cs);
        for (i, ch) in bytes.chunks(8).enumerate() {
            let mut b = [0u8; 8];
            b[..ch.len()].copy_from_slice(ch);
            words[i] = u64::from_le_bytes(b);
        }
        self.contacts.put(0, &words)?;
        self.w0.put(0, &w0)?;
        self.h0.put(0, &h0)?;
        self.p0.put(0, &p0)?;
        // level 1: its contacts by command and their exponents
        let up = &level.upper;
        assert!(up.contacts.len() <= MAXC1, "more level-1 contacts than a section holds");
        let mut c1 = Contacts1::default();
        let mut w1 = vec![0i32; NW1];
        let mut g1 = vec![0u64; NW1];
        for (i, c) in up.contacts.iter().enumerate() {
            c1.uid[i] = u32::from(c.uid);
            c1.order[i] = c.order as u32;
            c1.seed[i] = c.seed;
            for j in 0..DIGITS1 {
                for b in 0..BUCKETS {
                    w1[(i * DIGITS1 + j) * BUCKETS + b] = c.w[j][b];
                    g1[(i * DIGITS1 + j) * BUCKETS + b] = c.g2[j][b];
                }
            }
        }
        c1.n = up.contacts.len() as u32;
        let mut words1 = vec![0u64; self.contacts1.len];
        for (i, ch) in pod_bytes(&c1).chunks(8).enumerate() {
            let mut b = [0u8; 8];
            b[..ch.len()].copy_from_slice(ch);
            words1[i] = u64::from_le_bytes(b);
        }
        self.contacts1.put(0, &words1)?;
        self.w10.put(0, &w1)?;
        self.g10.put(0, &g1)?;
        Ok((w0, h0, p0))
    }

    /// The slots each of the level's contacts holds over every ring's store, into `Contact::held`, and the total. The first read sweeps
    /// the stores (`census`); after it the census is the last one moved by the sections' foundings (`census_moved`), each a slot
    /// gained by its founder and one lost by the site it displaced, and set again by every purge's sweep.
    pub fn held(&mut self, level: &mut Level) -> Result<()> {
        let n = usize::from(u16::MAX) + 1;
        let base = match self.census_base.take() {
            Some(mut base) => {
                let delta = self.census_delta.all()?;
                for (b, &d) in base.iter_mut().zip(&delta) {
                    *b += i64::from(d);
                }
                base
            }
            None => {
                let h = self.sweep(level)?;
                let mut base = vec![0i64; n];
                for (i, c) in level.contacts.iter().enumerate() {
                    base[c.uid as usize] = h[i] as i64;
                }
                base
            }
        };
        self.census_delta.put(0, &vec![0i32; n])?;
        for c in level.contacts.iter_mut() {
            c.held = base[c.uid as usize].max(0) as u64;
        }
        self.census_base = Some(base);
        level.total = self.rooms.iter().map(|&r| 1u64 << r).sum();
        Ok(())
    }

    /// The contacts' index by id for the census kernels (255: none).
    fn index_of(level: &Level) -> Vec<u8> {
        let mut idx = vec![255u8; usize::from(u16::MAX) + 1];
        for (i, c) in level.contacts.iter().enumerate() {
            idx[c.uid as usize] = i as u8;
        }
        idx
    }

    /// The slots each contact holds, read by a sweep of every ring's store (`census`).
    pub fn sweep(&self, level: &Level) -> Result<Vec<u64>> {
        let map = Buffer::from(&Self::index_of(level))?;
        let out: Buffer<u64> = Buffer::zeroed(MAXC)?;
        let k = self.module.kernel("census")?;
        for d in 0..3 {
            let slots: u64 = 1 << self.rooms[d];
            let sw = slot_words(d) as i32;
            k.launch(self.card.multiprocessors * 8, 256, 0, &[&self.sites[d].ptr, &slots, &sw, &map.ptr, &out.ptr])?;
        }
        self.card.sync()?;
        out.all()
    }

    /// Empty the sites of the contacts marked dead; the sweep counts the slots that stay for the level's contacts as they stand after
    /// its decision, which is the census the next laps' foundings move.
    pub fn purge(&mut self, dead: &[bool], level: &Level) -> Result<()> {
        if !dead.iter().any(|&d| d) {
            return Ok(());
        }
        let mut bits = vec![0u32; 1 << 11];
        for (uid, &d) in dead.iter().enumerate() {
            if d {
                bits[uid >> 5] |= 1 << (uid & 31);
            }
        }
        self.dead.put(0, &bits)?;
        let map = Buffer::from(&Self::index_of(level))?;
        let out: Buffer<u64> = Buffer::zeroed(MAXC)?;
        let k = self.module.kernel("purge")?;
        for d in 0..3 {
            let slots: u64 = 1 << self.rooms[d];
            let digit = d as i32;
            k.launch(self.card.multiprocessors * 8, 256, 0, &[&self.sites[d].ptr, &slots, &digit, &self.dead.ptr, &map.ptr, &out.ptr])?;
        }
        self.card.sync()?;
        let h = out.all()?;
        let mut base = vec![0i64; usize::from(u16::MAX) + 1];
        for (i, c) in level.contacts.iter().enumerate() {
            base[c.uid as usize] = h[i] as i64;
        }
        self.census_delta.put(0, &vec![0i32; usize::from(u16::MAX) + 1])?;
        self.census_base = Some(base);
        Ok(())
    }

    fn tables1(&self, by_futures: bool) -> Tables1 {
        Tables1 {
            t: [self.sites1[0].ptr, self.sites1[1].ptr, self.sites1[2].ptr, self.sites1[3].ptr, self.sites1[4].ptr],
            f: [self.futures[0].ptr, self.futures[1].ptr, self.futures[2].ptr],
            room: self.room1,
            by_futures: u32::from(by_futures),
        }
    }

    /// The stores read back, ring by ring (for a saved state or a read of their census).
    pub fn stores(&self) -> Result<Vec<Vec<u32>>> {
        self.sites.iter().map(Buffer::all).collect()
    }

    pub fn load_stores(&self, stores: &(Vec<Vec<u32>>, Vec<Vec<u32>>)) -> Result<()> {
        for (b, s) in self.sites.iter().zip(&stores.0) {
            b.put(0, s)?;
        }
        for (b, s) in self.sites1.iter().chain(&self.futures).zip(&stores.1) {
            if s.len() == b.len {
                b.put(0, s)?;
            }
        }
        Ok(())
    }

    /// Level 1's stores read back: its five rings' stores, then its three future stores.
    pub fn stores1(&self) -> Result<Vec<Vec<u32>>> {
        self.sites1.iter().chain(&self.futures).map(Buffer::all).collect()
    }
}

fn pod_bytes<T: Copy>(c: &T) -> &[u8] {
    // SAFETY: called on `repr(C)` structs of integers; their bytes are read for the copy to the card, the trailing padding included
    // (it is never read on the card).
    #[allow(unsafe_code)]
    unsafe {
        core::slice::from_raw_parts(c as *const T as *const u8, core::mem::size_of::<T>())
    }
}

fn unsafe_bytes(c: &Contacts) -> &[u8] {
    // SAFETY: `Contacts` is `repr(C)` of integers with no padding that is read; viewing it as bytes reads only initialized memory
    // (the trailing padding after `n` is not copied past the struct's size).
    #[allow(unsafe_code)]
    unsafe {
        core::slice::from_raw_parts(c as *const Contacts as *const u8, core::mem::size_of::<Contacts>())
    }
}
