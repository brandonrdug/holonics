//! Level 0 on the card: the site stores held on the card, a section run by `level_section` (one warp a stream, the block's warps one
//! walker), and the walkers merged into the level's exponents as their mean. The level's decisions (founding, rest) are the
//! law crate's (`holonics_hnn::level::Level::decide`); the card empties the dead contacts' sites with `purge`.

use crate::driver::{Buffer, Card, Module, Result};
use holonics_hnn::boundary::open_sites;
use holonics_hnn::level::{slot_words, Level, BUCKETS, DELAYS, DIGITS, LAGS};
use holonics_hnn::word;

pub const MAXC: usize = 64;
/// Words of a stream's delay rings and closure on the card (the kernel's `Delays`: five 8-byte words, two 4-byte counts, the units
/// and their charges).
const DELAY_WORDS: usize = (5 * 8 + 2 * 4 + 2 * DELAYS) / 4;
pub const NW: usize = MAXC * DIGITS * BUCKETS;

#[repr(C)]
#[derive(Clone, Copy)]
struct Tables {
    t: [u64; 3],
    room: [u32; 3],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Contacts {
    uid: [u32; MAXC],
    mask: [u32; MAXC],
    seed: [u64; MAXC],
    standing: [u32; MAXC],
    n: u32,
}

crate::arg!(Tables);

impl Default for Contacts {
    fn default() -> Self {
        Contacts { uid: [0; MAXC], mask: [0; MAXC], seed: [0; MAXC], standing: [0; MAXC], n: 0 }
    }
}

/// The card's side of a level: its stores, its streams' units behind, and the buffers a section reads and writes.
pub struct CardLevel<'c> {
    pub card: &'c Card,
    module: Module,
    pub sites: Vec<Buffer<u32>>,
    pub rooms: [u32; 3],
    pub blocks: u32,
    pub warps: u32,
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
}

impl<'c> CardLevel<'c> {
    /// Stores of `2^rooms[k]` slots on the card, and `blocks` walkers of `warps` streams reading `places` units a section.
    pub fn new(card: &'c Card, rooms: [u32; 3], blocks: u32, warps: u32, places: u32) -> Result<CardLevel<'c>> {
        let module = Module::load(include_bytes!(concat!(env!("OUT_DIR"), "/level.ptx")))?;
        let sites = (0..3).map(|k| Buffer::zeroed(slot_words(k) << rooms[k])).collect::<Result<Vec<_>>>()?;
        let streams = (blocks * warps) as usize;
        let open2: Vec<u16> = (0..5u8).flat_map(|a| (0..7u8).map(move |b| open_sites(2, &[a, b]))).collect();
        let empty = vec![0x00FF_FFFFu32; streams * LAGS];
        Ok(CardLevel {
            card,
            module,
            sites,
            rooms,
            blocks,
            warps,
            places,
            hist: Buffer::from(&empty)?,
            delays: Buffer::zeroed(streams * DELAY_WORDS)?,
            input: Buffer::zeroed(streams * places as usize)?,
            code: Buffer::zeroed(streams * places as usize)?,
            contacts: Buffer::zeroed(core::mem::size_of::<Contacts>().div_ceil(8))?,
            w0: Buffer::zeroed(NW)?,
            h0: Buffer::zeroed(NW)?,
            out_w: Buffer::zeroed(blocks as usize * NW)?,
            out_h: Buffer::zeroed(blocks as usize * NW)?,
            out_save: Buffer::zeroed(blocks as usize * MAXC)?,
            out_loo: Buffer::zeroed(blocks as usize * MAXC)?,
            lg: Buffer::from(&word::lg_table())?,
            ex: Buffer::from(&word::ex_table())?,
            open2: Buffer::from(&open2)?,
            dead: Buffer::zeroed(1 << 11)?,
        })
    }

    pub fn streams(&self) -> usize {
        (self.blocks * self.warps) as usize
    }

    /// Every stream's units behind and its delay rings, to be put back after a read that borrows the streams.
    pub fn save_hist(&self) -> Result<(Vec<u32>, Vec<u32>)> {
        Ok((self.hist.all()?, self.delays.all()?))
    }

    pub fn load_hist(&self, h: &(Vec<u32>, Vec<u32>)) -> Result<()> {
        self.hist.put(0, &h.0)?;
        self.delays.put(0, &h.1)
    }

    /// Each stream continued `n` units from the units behind it, with the standing face run forward (`level_release`).
    pub fn release(&mut self, level: &Level, n: u32, seed: u64) -> Result<Vec<u8>> {
        self.upload(level)?;
        let octet_of: Vec<u8> = (0..315u32)
            .map(|i| holonics_hnn::boundary::octet([(i / 63) as u8, (i / 9 % 7) as u8, (i % 9) as u8]).unwrap_or(255))
            .collect();
        let oo = Buffer::from(&octet_of)?;
        let out: Buffer<u8> = Buffer::zeroed(self.streams() * n as usize)?;
        let tables = Tables { t: [self.sites[0].ptr, self.sites[1].ptr, self.sites[2].ptr], room: self.rooms };
        let k = self.module.kernel("level_release")?;
        k.launch(
            self.blocks,
            32 * self.warps,
            0,
            &[&self.hist.ptr, &self.delays.ptr, &tables, &self.contacts.ptr, &self.w0.ptr, &self.lg.ptr, &self.ex.ptr, &self.open2.ptr, &oo.ptr, &seed, &n, &out.ptr],
        )?;
        self.card.sync()?;
        out.all()
    }

    /// One section: `input` holds `places` units for each stream in turn (see `level_section`). Returns each place's news, in
    /// `2^-16` of a bit. Where `learn`, the walkers' exponents are merged into `level` and the trials' and standing rings'
    /// savings are added to theirs.
    pub fn section(&mut self, level: &mut Level, input: &[u16], learn: bool) -> Result<Vec<i32>> {
        assert_eq!(input.len(), self.streams() * self.places as usize);
        assert!(level.contacts.len() <= MAXC, "more contacts than a section holds");
        let (_w0, _h0) = self.upload(level)?;
        self.input.put(0, input)?;
        let tables = Tables {
            t: [self.sites[0].ptr, self.sites[1].ptr, self.sites[2].ptr],
            room: self.rooms,
        };
        let k = self.module.kernel("level_section")?;
        // the kernel's arguments in its order: in, places, hist, delays, Tables, contacts, w0, h0, out_w, out_h, out_save, out_loo, code,
        // LG, EX, open2, learn
        k.launch(
            self.blocks,
            32 * self.warps,
            0,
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
            ],
        )?;
        self.card.sync()?;
        let code = self.code.all()?;
        if learn {
            let ow = self.out_w.all()?;
            let oh = self.out_h.all()?;
            let os = self.out_save.all()?;
            let ol = self.out_loo.all()?;
            for (i, c) in level.contacts.iter_mut().enumerate() {
                for k in 0..DIGITS {
                    for b in 0..BUCKETS {
                        let j = (i * DIGITS + k) * BUCKETS + b;
                        // the walkers merged as the mean of their exponents and of their running squares (all began at w0)
                        let blocks = i128::from(self.blocks);
                        let (mut ws, mut gs) = (0i128, 0i128);
                        for blk in 0..self.blocks as usize {
                            ws += i128::from(ow[blk * NW + j]);
                            gs += i128::from(oh[blk * NW + j]);
                        }
                        c.w[k][b] = (ws / blocks) as i32;
                        c.g2[k][b] = (gs / blocks) as u64;
                    }
                }
                for blk in 0..self.blocks as usize {
                    c.save += os[blk * MAXC + i];
                    c.loo += ol[blk * MAXC + i];
                }
            }
        }
        Ok(code)
    }

    /// The level's contacts and exponents put on the card; returns the exponents and their squares as put.
    fn upload(&self, level: &Level) -> Result<(Vec<i32>, Vec<u64>)> {
        let mut cs = Contacts::default();
        let mut w0 = vec![0i32; NW];
        let mut h0 = vec![0u64; NW];
        for (i, c) in level.contacts.iter().enumerate() {
            cs.uid[i] = u32::from(c.uid);
            cs.mask[i] = c.mask;
            cs.seed[i] = c.seed;
            cs.standing[i] = u32::from(c.standing);
            for k in 0..DIGITS {
                for b in 0..BUCKETS {
                    w0[(i * DIGITS + k) * BUCKETS + b] = c.w[k][b];
                    h0[(i * DIGITS + k) * BUCKETS + b] = c.g2[k][b];
                }
            }
        }
        cs.n = level.contacts.len() as u32;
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
        Ok((w0, h0))
    }

    /// Empty the sites of the contacts marked dead.
    pub fn purge(&self, dead: &[bool]) -> Result<()> {
        let mut bits = vec![0u32; 1 << 11];
        for (uid, &d) in dead.iter().enumerate() {
            if d {
                bits[uid >> 5] |= 1 << (uid & 31);
            }
        }
        self.dead.put(0, &bits)?;
        let k = self.module.kernel("purge")?;
        for d in 0..3 {
            let slots: u64 = 1 << self.rooms[d];
            let digit = d as i32;
            k.launch(self.card.multiprocessors * 8, 256, 0, &[&self.sites[d].ptr, &slots, &digit, &self.dead.ptr])?;
        }
        self.card.sync()
    }

    /// The stores read back, ring by ring (for a saved state or a read of their census).
    pub fn stores(&self) -> Result<Vec<Vec<u32>>> {
        self.sites.iter().map(Buffer::all).collect()
    }

    pub fn load_stores(&self, stores: &[Vec<u32>]) -> Result<()> {
        for (b, s) in self.sites.iter().zip(stores) {
            b.put(0, s)?;
        }
        Ok(())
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
