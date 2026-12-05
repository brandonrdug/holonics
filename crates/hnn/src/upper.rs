//! Level 1: the level above, over the particles level 0 closes where its news peaks (docs/THE_LEVEL.md, level 1).
//!
//! A particle is named by the chain of its octets; its word is that name's site on five rings of coprime length (5, 7, 9, 11, 13:
//! 45,045 names, PR 1475 §7.4). Level 1 has its own face, released ring by ring as level 0's is, over contacts that read the particles
//! behind, and its own receipt: at each closure it is charged with the particle that closed, read against what it had given. Then it
//! gives the particle now open: its released word (each ring's most likely site, given the sites released before it) and that word's
//! code are what level 0 reads of it, as one base source (`level::INTENT`): the encoder's particle, which level 0 spells. No covector
//! crosses between the levels.
//!
//! Lean owner: `HolonicsResearch.Compression.SymbolWord` (the word on coprime rings); the face and step are level 0's.

use crate::boundary::{octet, word, RINGS};
use crate::level::{bucket, code, face, mix, step, Sites, BUCKETS, PRIOR};
use crate::word::{lg, FACE_BITS};

/// The rings of a particle's word, in the order level 1 releases them.
pub const RINGS1: [u8; 5] = [5, 7, 9, 11, 13];
pub const DIGITS1: usize = RINGS1.len();
/// The particles behind a contact of level 1 may read (orders 0 to 3).
pub const ORDERS: usize = 4;

const ONE: i64 = 1 << FACE_BITS;

/// A particle's word: its name's site on each ring.
pub fn digits(name: u64) -> [u8; DIGITS1] {
    let mut d = [0u8; DIGITS1];
    for (j, x) in d.iter_mut().enumerate() {
        *x = (name % u64::from(RINGS1[j])) as u8;
    }
    d
}

/// The name a released word stands for, as level 0 reads it.
pub fn word_name(d: &[u8; DIGITS1]) -> u64 {
    d.iter().fold(0x3C6E_F372_FE94_F82B, |h, &x| mix(h, u64::from(x) + 1))
}

/// A contact of level 1: the particles `order` behind (all of each), read as one site.
#[derive(Clone)]
pub struct Contact1 {
    pub uid: u16,
    pub order: usize,
    pub seed: u64,
    pub w: [[i32; BUCKETS]; DIGITS1],
    pub g2: [[u64; BUCKETS]; DIGITS1],
}

#[derive(Clone)]
pub struct Upper {
    pub sites: Vec<Sites>,
    pub contacts: Vec<Contact1>,
    /// Each particle's future: the counts of the octet that opened the particle after it, on the octet's own rings (5, 7, 9),
    /// keyed by the particle's spelling with the sites already released, as level 0's face keys its sites.
    pub futures: Vec<Sites>,
    /// Name the particles by their futures (the particle's most likely next octet and that octet's share), in place of their
    /// spelling (PR 1480 section 7, item 1).
    pub by_futures: bool,
}

/// The contact id the future store's sites carry.
pub const FUTURE_UID: u16 = 31;
/// The name of a particle whose future the store does not hold.
pub const UNKNOWN: u64 = 0x9B05_688C_2B3E_6C1F;

/// What level 1 gives the particle now open: its released word's name and that word's code in whole bits (to 15).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Intent {
    pub name: u64,
    pub bits: u8,
}

impl Upper {
    /// Level 1 with stores of `2^room` slots a ring and no contacts (it reads nothing until contacts are given).
    pub fn new(room: u32) -> Upper {
        Upper {
            sites: RINGS1.iter().map(|&m| Sites::of(m as usize, room)).collect(),
            contacts: Vec::new(),
            futures: RINGS.iter().map(|&m| Sites::of(m as usize, room)).collect(),
            by_futures: false,
        }
    }

    fn future_key(spelling: u64, pre: u64, k: usize) -> u64 {
        mix(mix(spelling, 0x1F83_D9AB_FB41_BD6B), mix(pre, k as u64 + 277))
    }

    /// The particle `spelling` was followed by a particle that opened with `first`: its future is charged, ring by ring.
    pub fn charge_future(&mut self, spelling: u64, first: u8) {
        let d = word(first);
        let mut pre = 0x5151u64;
        for k in 0..RINGS.len() {
            let key = Self::future_key(spelling, pre, k);
            let o = match self.futures[k].find(key, FUTURE_UID) {
                Some(s) => s,
                None => self.futures[k].make(key, FUTURE_UID),
            };
            self.futures[k].deposit(o, d[k] as usize);
            pre = mix(pre, u64::from(d[k]) + 1);
        }
    }

    /// A particle's name by its future (docs/THE_LEVEL.md, level 1): the octet its future store releases ring by ring, each ring's
    /// most charged site given the sites released before it, so particles that are most often followed alike share a name.
    /// `UNKNOWN` where the store holds nothing of it.
    pub fn name_of(&self, spelling: u64) -> u64 {
        let mut d = [0u8; 3];
        let mut pre = 0x5151u64;
        for k in 0..RINGS.len() {
            let Some(s) = self.futures[k].find(Self::future_key(spelling, pre, k), FUTURE_UID) else { return UNKNOWN };
            let (c, _) = self.futures[k].seen(s);
            let m = RINGS[k] as usize;
            let r = (0..m).max_by_key(|&r| (c[r], std::cmp::Reverse(r))).unwrap_or(0);
            d[k] = r as u8;
            pre = mix(pre, r as u64 + 1);
        }
        mix(0x7137_449F_D1E2_A5C3, octet(d).map_or(0x1FF, u64::from))
    }

    /// Contacts of every order up to `orders`, each from an opening exponent of `w0`, by command.
    pub fn with_orders(mut self, orders: usize, w0: i32) -> Upper {
        for order in 0..orders.min(ORDERS) {
            let uid = order as u16 + 1;
            self.contacts.push(Contact1 {
                uid,
                order,
                seed: mix(0x5BE0_CD19_137E_2179, order as u64 + 1),
                w: [[w0; BUCKETS]; DIGITS1],
                g2: [[0; BUCKETS]; DIGITS1],
            });
        }
        self
    }

    fn key(&self, c: &Contact1, ctx: &[u64]) -> u64 {
        ctx.iter().take(c.order).fold(c.seed, |h, &n| mix(h, n ^ 0x77))
    }

    /// One pass of the face over the next particle's word with `ctx` the particles behind it (newest first). With `target`, each ring
    /// is read at the target's site and the pass returns the target's code; with `learn` the face steps and its stores are charged.
    /// Without a target each ring releases its most likely site. Returns the code of the word read (the target's, or the released
    /// one's) and the word.
    pub fn pass(&mut self, ctx: &[u64], target: Option<[u8; DIGITS1]>, learn: bool) -> (i64, [u8; DIGITS1]) {
        let n = self.contacts.len();
        let keys: Vec<u64> = self.contacts.iter().map(|c| self.key(c, ctx)).collect();
        let mut released = [0u8; DIGITS1];
        let mut news = 0i64;
        let mut pre = 0x2545_F491_4F6C_DD1Du64;
        for j in 0..DIGITS1 {
            let m = RINGS1[j] as usize;
            let open: u16 = (1 << m) - 1;
            let mut slot = vec![usize::MAX; n];
            let mut kj = vec![0u64; n];
            let mut bk = vec![0usize; n];
            let mut ell = vec![[0i64; 16]; n];
            let mut zraw = [0i64; 16];
            for i in 0..n {
                kj[i] = mix(keys[i], mix(pre, j as u64 + 177));
                if let Some(s) = self.sites[j].find(kj[i], self.contacts[i].uid) {
                    slot[i] = s;
                    let (cnt, tot) = self.sites[j].seen(s);
                    let lt = lg(u64::from(PRIOR * tot + m as u32));
                    for r in 0..m {
                        ell[i][r] = lg(u64::from(PRIOR * cnt[r] + 1)) - lt;
                    }
                    bk[i] = bucket(tot);
                    let w = i64::from(self.contacts[i].w[j][bk[i]]);
                    for r in 0..m {
                        zraw[r] += w * ell[i][r];
                    }
                }
            }
            let z: Vec<i64> = zraw[..m].iter().map(|&v| v >> FACE_BITS).collect();
            let mut e = [0u64; 16];
            let s = face(&z, open, &mut e);
            let d = match target {
                Some(t) => t[j] as usize,
                None => (0..m).max_by_key(|&r| (e[r], std::cmp::Reverse(r))).unwrap_or(0),
            };
            news += code(s, e[d]);
            if learn {
                let t: Vec<i64> = (0..m).map(|r| i64::from(r == d) * ONE - ((e[r] << FACE_BITS) / s) as i64).collect();
                for i in 0..n {
                    if slot[i] != usize::MAX {
                        let g: i64 = (0..m).map(|r| t[r] * ell[i][r]).sum::<i64>() >> FACE_BITS;
                        let c = &mut self.contacts[i];
                        step(&mut c.w[j][bk[i]], &mut c.g2[j][bk[i]], g);
                    }
                }
                for i in 0..n {
                    let o = if slot[i] != usize::MAX { slot[i] } else { self.sites[j].make(kj[i], self.contacts[i].uid) };
                    self.sites[j].deposit(o, d);
                }
            }
            released[j] = d as u8;
            pre = mix(pre, d as u64 + 1);
        }
        (news, released)
    }

    /// A particle closed (the newest of `closed`, spellings), followed by a particle that opened with `first`: where level 1 names by
    /// futures its future is charged (where `learn`) and its name joins `names`; level 1 reads the newest unit (name or spelling)
    /// against the ones before it, steps and charges where `learn`, then gives the particle now open. Returns the closed particle's
    /// code at level 1 and the intent.
    pub fn close(&mut self, closed: &[u64; ORDERS + 1], first: u8, names: &mut [u64; ORDERS + 1], learn: bool) -> (i64, Intent) {
        if learn && self.by_futures {
            self.charge_future(closed[0], first);
        }
        names.rotate_right(1);
        names[0] = if self.by_futures { self.name_of(closed[0]) } else { closed[0] };
        let units = *names;
        let (news, _) = self.pass(&units[1..], Some(digits(units[0])), learn);
        let (bits, word) = self.pass(&units[..ORDERS], None, false);
        (news, Intent { name: word_name(&word), bits: (bits >> FACE_BITS).clamp(0, 15) as u8 })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A particle that always follows another is given once level 1 has read the pair: its intent names it, cheaper each time.
    #[test]
    fn level_one_learns_a_particle_that_follows_another() {
        let mut up = Upper::new(10).with_orders(2, (1 << FACE_BITS) / 4);
        let (a, b) = (0xAAAA_0000_1234u64, 0xBBBB_0000_5678u64);
        let mut costs = Vec::new();
        let mut names = [0u64; ORDERS + 1];
        for _ in 0..30 {
            names = [a, 0, 0, 0, 0];
            let (news, _) = up.close(&[b, a, 0, 0, 0], b'x', &mut names, true);
            costs.push(news);
            names = [b, 0, 0, 0, 0];
            up.close(&[a, b, 0, 0, 0], b'x', &mut names, true);
        }
        assert!(costs[29] < costs[0] / 4, "{costs:?}");
        names = [b, 0, 0, 0, 0];
        let (_, intent) = up.close(&[a, b, 0, 0, 0], b'x', &mut names, false);
        assert_eq!(intent.name, word_name(&digits(b)), "after `a` level 1 gives `b`");
    }

    /// Particles followed alike share a name: two spellings each followed by a space are one name, one followed by `e` another.
    #[test]
    fn particles_followed_alike_share_a_name() {
        let mut up = Upper::new(10);
        up.by_futures = true;
        let (the, an, wh) = (0x111u64, 0x222u64, 0x333u64);
        assert_eq!(up.name_of(the), UNKNOWN);
        for _ in 0..6 {
            up.charge_future(the, b' ');
            up.charge_future(an, b' ');
            up.charge_future(wh, b'e');
        }
        up.charge_future(an, b'd');
        assert_eq!(up.name_of(the), up.name_of(an), "both most often followed by a space");
        assert_ne!(up.name_of(the), up.name_of(wh));
    }
}
