//! [definition; the lead, November 30, Brandon's message of 17:46 UTC ("What about arithmetic and code reinforcement tension in the
//! theory?") and of November 21 04:54 UTC ("do not expect arithmetic or code success without tension reinforcement")] **The code world**:
//! records of one-line Python expressions and what the interpreter prints for them, each kind a law over operands the draw varies, held
//! beside the arithmetic world and read by the same terrain ([`holonics_engine::field::PassTerrain::code`]). A record is written as an
//! interpreter's session writes it: `>>> EXPRESSION`, a line feed, the printed value. Terrain at the exterior (CLAUDE.md, "No catered
//! machinery"): the interpreter is the receiver that fixes each answer, an authored routine at declared widths, never the machine's.
//!
//! Why: under one tension a kind ([`holonics_engine::field::TerrainKinds`]) each kind is a store charged by what its records cost her, so a
//! kind she misses is given more of the section and one she holds gives its sites back; that is reinforcement as the theory states it, a
//! tension the reader can still absorb. The code kinds stand beside the arithmetic kinds so each is held by its own tension, and their laws
//! are the moves the cross world reads on symbols (a reversal, a length, a count, an order) written in a programming language's notation.

use crate::world::{held, mix};

/// The code world's kinds, each one law: a word's length, its reversal by a slice, its capitals, a list sorted, a list's largest, a list's
/// sum, a letter's count in a word, an item's place in a list.
pub const KINDS: [&str; 8] = ["len", "slice", "upper", "sorted", "max", "sum", "count", "index"];

const LETTERS: &[u8] = b"abcdefghijklmnopqrstuvwxyz";

/// The code world's key apart from the other worlds' draws.
const CODE_KEY: u64 = 0x636f_6465_5f77_6f72;

/// One record of kind `kind` drawn from the stream `z`: the expression after the prompt and the printed value.
fn draw(kind: usize, z: &mut u64) -> (String, String) {
    let mut next = |n: u64| {
        *z = mix(*z);
        *z % n
    };
    let word = |len: u64, next: &mut dyn FnMut(u64) -> u64| -> String { (0..len).map(|_| LETTERS[next(LETTERS.len() as u64) as usize] as char).collect() };
    let list = |len: u64, next: &mut dyn FnMut(u64) -> u64| -> Vec<u64> { (0..len).map(|_| next(10)).collect() };
    let show = |v: &[u64]| format!("[{}]", v.iter().map(u64::to_string).collect::<Vec<_>>().join(", "));
    match KINDS[kind % KINDS.len()] {
        "len" => {
            let w = word(1 + next(9), &mut next);
            (format!("len(\"{w}\")"), w.len().to_string())
        }
        "slice" => {
            let w = word(2 + next(6), &mut next);
            (format!("\"{w}\"[::-1]"), w.chars().rev().collect())
        }
        "upper" => {
            let w = word(2 + next(6), &mut next);
            (format!("\"{w}\".upper()"), w.to_ascii_uppercase())
        }
        "sorted" => {
            let v = list(2 + next(5), &mut next);
            let mut s = v.clone();
            s.sort_unstable();
            (format!("sorted({})", show(&v)), show(&s))
        }
        "max" => {
            let v = list(2 + next(5), &mut next);
            (format!("max({})", show(&v)), v.iter().max().copied().unwrap_or(0).to_string())
        }
        "sum" => {
            let v = list(2 + next(4), &mut next);
            (format!("sum({})", show(&v)), v.iter().sum::<u64>().to_string())
        }
        "count" => {
            // [the lead, November 30] Letters from a palette of three, so a letter stands in a word none to all of its times, and the
            // counted letter from the palette: drawn from the word itself, the count stood at one in eight of eight held records.
            let palette: Vec<u8> = (0..3).map(|_| LETTERS[next(LETTERS.len() as u64) as usize]).collect();
            let w: String = (0..3 + next(6)).map(|_| palette[next(3) as usize] as char).collect();
            let c = palette[next(3) as usize] as char;
            (format!("\"{w}\".count(\"{c}\")"), w.chars().filter(|&x| x == c).count().to_string())
        }
        _ => {
            let v = list(2 + next(5), &mut next);
            let at = next(v.len() as u64) as usize;
            let first = v.iter().position(|&x| x == v[at]).unwrap_or(at);
            (format!("{}.index({})", show(&v), v[at]), first.to_string())
        }
    }
}

/// [definition; the lead, November 30] **The code world's record of kind `kind` at draw `key`**: `>>> EXPRESSION` and the printed value,
/// never held ([`held`], one expression in sixteen by its own octets' key; a held draw is drawn again in its stream).
pub fn record(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    let mut z = mix(key ^ (kind as u64).wrapping_mul(0xA24B_AED4_963E_E407) ^ CODE_KEY);
    loop {
        let (e, a) = draw(kind, &mut z);
        let expression = format!(">>> {e}").into_bytes();
        if !held(&expression) {
            return (expression, a.into_bytes());
        }
    }
}

/// [measurement; the lead, November 30] **A held record of the code world** of kind `kind` at draw `key`: a ruler's row, never a section's.
pub fn record_held(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    let mut z = mix(key ^ (kind as u64).wrapping_mul(0xA24B_AED4_963E_E407) ^ CODE_KEY ^ 0x6865_6c64);
    loop {
        let (e, a) = draw(kind, &mut z);
        let expression = format!(">>> {e}").into_bytes();
        if held(&expression) {
            return (expression, a.into_bytes());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [definition; the lead, November 30] Every kind writes its interpreter's value, no record is held, and every held record is.
    #[test]
    fn the_code_world_writes_what_the_interpreter_prints() {
        let mut z = 7u64;
        let cases: Vec<(String, String)> = (0..KINDS.len()).map(|k| draw(k, &mut z)).collect();
        for (e, a) in &cases {
            assert!(!e.is_empty() && !a.is_empty(), "{e} {a}");
        }
        for kind in 0..KINDS.len() {
            for key in 0..400u64 {
                let (e, a) = record(kind, key);
                assert!(e.starts_with(b">>> ") && !held(&e) && !a.is_empty(), "{}", String::from_utf8_lossy(&e));
                let (h, _) = record_held(kind, key);
                assert!(held(&h));
            }
        }
        let mut z = 1u64;
        let mut counts = std::collections::BTreeSet::new();
        for _ in 0..200 {
            let (e, a) = draw(1, &mut z);
            let w = e.trim_start_matches('"').split('"').next().unwrap().to_string();
            assert_eq!(a, w.chars().rev().collect::<String>(), "{e}");
            let (e, a) = draw(6, &mut z);
            let parts: Vec<&str> = e.split('"').collect();
            assert_eq!(a, parts[1].matches(parts[3]).count().to_string(), "{e}");
            counts.insert(a);
            let (e, a) = draw(7, &mut z);
            let (list, item) = e.trim_end_matches(')').split_once("].index(").unwrap();
            let v: Vec<&str> = list.trim_start_matches('[').split(", ").collect();
            assert_eq!(a, v.iter().position(|x| *x == item).unwrap().to_string(), "{e}");
        }
        assert!(["0", "1", "2", "3"].iter().all(|c| counts.contains(*c)), "a count stands at none, one and more: {counts:?}");
    }
}
