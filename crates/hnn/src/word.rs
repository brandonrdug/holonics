//! A value as a word: the face's logarithms and powers of two in integers.
//!
//! The face multiplies ratios of counts raised to learned exponents (docs/THE_LEVEL.md, the face). Its product is carried as a sum
//! of base-2 logarithms on a grid of `2^-FACE_BITS` of a bit, and released back to a ratio by a power of two. Neither is a
//! transcendental term: `lg` reads the place of a count's leading digit and a table of `log2(1 + i/1024)`, and `ex` multiplies
//! by a table of the powers of `r`, the root of `x^1024 = 1/2`, which is algebraic. Both tables are computed here in integers by
//! squaring (no float, no series), once, and a value between two entries is joined by its chord, whose error is a hundredth of the
//! grid (`a_chord_between_entries_stays_inside_the_grid`).
//!
//! Lean owner: `HolonicsResearch.Compression.SymbolWord` names the word; the chord bound is the convexity of `log2`.

use std::sync::OnceLock;

/// The face's grain: logarithms are counted in `2^-FACE_BITS` of a bit. The plan's choice (December 5): the face's `2^z` is a
/// shift and an integer power of a root of `x^65536 = 2`. `agent-inferred`: sixteen places hold a ratio of counts below 2^16
/// to under a hundredth of its own smallest step.
pub const FACE_BITS: u32 = 16;

/// Entries in each table, less one (the chord joins entry `i` to `i + 1`).
const TABLE_BITS: u32 = 10;
const TABLE: usize = 1 << TABLE_BITS;

/// The tables' own fixed point (places below the unit), kept wider than the grid so the chord's rounding stays under it.
const TABLE_PLACES: u32 = 30;

struct Tables {
    /// `log2(1 + i/1024)` in `2^-TABLE_PLACES`, for `i` in `0..=1024`.
    lg: Vec<u64>,
    /// `2^(-i/1024)` in `2^-TABLE_PLACES` of one, for `i` in `0..=1024`.
    ex: Vec<u64>,
}

/// `log2(y)` for `y` in `[1, 2)` given in `2^-62`, returned in `2^-TABLE_PLACES`: each squaring of `y` reads one binary digit
/// of its logarithm (a digit is 1 where the square passes 2, and then the square is halved).
fn lg_unit(mut y: u128) -> u64 {
    const ONE: u128 = 1 << 62;
    let mut out = 0u64;
    for _ in 0..TABLE_PLACES + 2 {
        y = (y * y) >> 62;
        out <<= 1;
        if y >= 2 * ONE {
            out |= 1;
            y >>= 1;
        }
    }
    // Two places past the table's, rounded to the nearest.
    (out + 2) >> 2
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let lg = (0..=TABLE).map(|i| lg_unit(((TABLE + i) as u128) << (62 - TABLE_BITS))).collect();
        // r = the largest word below one, in 2^-62, whose 1024th power does not pass one half: ten squarings each.
        const ONE: u128 = 1 << 62;
        let pow = |r: u128| (0..TABLE_BITS).fold(r, |x, _| (x * x) >> 62);
        let (mut lo, mut hi) = (ONE / 2, ONE);
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            if pow(mid) <= ONE / 2 { lo = mid } else { hi = mid }
        }
        let mut ex = Vec::with_capacity(TABLE + 1);
        let mut x = ONE;
        for _ in 0..=TABLE {
            ex.push(((x + (1 << (61 - TABLE_PLACES))) >> (62 - TABLE_PLACES)) as u64);
            x = (x * lo) >> 62;
        }
        Tables { lg, ex }
    })
}

/// The logarithm's table as the card reads it: `log2(1 + i/1024)` in `2^-30`, `i` in `0..=1024`.
pub fn lg_table() -> Vec<u64> {
    tables().lg.clone()
}

/// The power's table as the card reads it: `2^(-i/1024)` in `2^-30` of one, `i` in `0..=1024`.
pub fn ex_table() -> Vec<u64> {
    tables().ex.clone()
}

/// `log2(c)` of a positive count, in `2^-FACE_BITS` of a bit.
pub fn lg(c: u64) -> i64 {
    assert!(c > 0, "the logarithm of an empty count");
    let t = tables();
    let k = 63 - c.leading_zeros();
    let m = c << (63 - k);
    let i = ((m >> (63 - TABLE_BITS)) as usize) & (TABLE - 1);
    // the chord's position: the 32 places after the entry's (the card's form, a product that fits one register)
    let rest = (m >> (63 - TABLE_BITS - 32)) & 0xFFFF_FFFF;
    let (a, b) = (t.lg[i], t.lg[i + 1]);
    let frac = a + (((b - a) * rest) >> 32);
    let shift = TABLE_PLACES - FACE_BITS;
    ((k as i64) << FACE_BITS) + ((frac + (1 << (shift - 1))) >> shift) as i64
}

/// The places of the power `ex` returns below one.
pub const EX_PLACES: u32 = TABLE_PLACES;

/// `2^z` for `z <= 0` given in `2^-FACE_BITS` of a bit, returned in `2^-EX_PLACES` of one; zero once it falls under that grain.
pub fn ex(z: i64) -> u64 {
    assert!(z <= 0, "a power above one");
    let t = tables();
    let d = (-z) as u64;
    let n = d >> FACE_BITS;
    if n >= u64::from(EX_PLACES) {
        return 0;
    }
    let f = d & ((1 << FACE_BITS) - 1);
    let rest_bits = FACE_BITS - TABLE_BITS;
    let i = (f >> rest_bits) as usize;
    let rest = f & ((1 << rest_bits) - 1);
    let (a, b) = (t.ex[i], t.ex[i + 1]);
    let v = a - (((a - b) * rest) >> rest_bits);
    v >> n
}

/// [definition] `ln 2` in `2^-64` of one: the series `sum_k 1/(k 2^k)`, each term the whole quotient `floor(2^(64-k)/k)`, summed while
/// a term stands above the grain. Each quotient drops under one unit, so the word lies within 64 units of `2^-64` under `ln 2`
/// (`ln2_is_the_series_word`). A reading's mass is its squared receipt in nats, and the face counts in bits, so the mass of a
/// receipt `g` read in bits is `ln 2 g^2` (the formal thread's record of December 6, §3a).
pub const LN2: u64 = {
    let mut s: u128 = 0;
    let mut k: u32 = 1;
    while k < u64::BITS {
        s += ((1u128 << u64::BITS) >> k) / k as u128;
        k += 1;
    }
    s as u64
};

/// The high word of a product: `x y / 2^64`, the fraction's product where `y` is a fraction of one in `2^-64`.
pub fn mulhi(x: u64, y: u64) -> u64 {
    ((u128::from(x) * u128::from(y)) >> u64::BITS) as u64
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The exact powers of two land on whole bits, and the halving root's 1024th power is one half.
    #[test]
    fn powers_of_two_land_on_whole_bits() {
        for k in 0..63u32 {
            assert_eq!(lg(1u64 << k), i64::from(k) << FACE_BITS);
        }
        let t = tables();
        let half = 1u64 << (TABLE_PLACES - 1);
        assert!(t.ex[TABLE].abs_diff(half) <= 1, "{} against {}", t.ex[TABLE], half);
        assert_eq!(ex(0), 1u64 << EX_PLACES);
        assert_eq!(ex(-(1 << FACE_BITS)), 1u64 << (EX_PLACES - 1));
    }

    /// Between two entries the chord stays within a hundredth of the grid of the true logarithm, read here against products of
    /// counts: `lg(a b) = lg(a) + lg(b)` up to the rounding of three values.
    #[test]
    fn a_chord_between_entries_stays_inside_the_grid() {
        for a in [3u64, 5, 7, 11, 13, 1000, 65_521, 1_000_003] {
            for b in [3u64, 17, 255, 4099, 99_991] {
                let d = lg(a * b) - lg(a) - lg(b);
                assert!(d.abs() <= 2, "lg({a}*{b}) off by {d}");
            }
        }
    }

    /// The series word of `ln 2` against its known digits (`0xB17217F7D1CF79AB`, rounded down): under them by at most the
    /// terms' count.
    #[test]
    fn ln2_is_the_series_word() {
        let known: u64 = 0xB172_17F7_D1CF_79AB;
        assert!(LN2 <= known && known - LN2 <= 64, "{LN2:x}");
    }

    /// `ex` undoes `lg` on a ratio: `2^(lg c - lg C)` is `c / C` to the grid.
    #[test]
    fn a_power_undoes_a_logarithm() {
        for (c, cc) in [(1u64, 2u64), (3, 7), (5, 9), (1, 1000), (999, 1000)] {
            let p = ex(lg(c) - lg(cc));
            let want = ((c as u128) << EX_PLACES) / cc as u128;
            let err = (p as i128 - want as i128).unsigned_abs();
            assert!(err * (1 << FACE_BITS) <= want << 1, "{c}/{cc}: {p} against {want}");
        }
    }
}
