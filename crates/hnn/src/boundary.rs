//! The boundary: octets in and out, each named by a word of sites on coprime rings.
//!
//! A unit at level 0 is an octet. It is named by one site on each of three rings of coprime length, its residues (the Chinese
//! remainder names the octet back). The face releases the word ring by ring in this order, and each ring's face reads the sites
//! already released (the premise read of December 5: read apart the rings nearly double the code; released in order they read
//! under one class of 256). Nothing here knows what kind of stream the octets carry.
//!
//! Lean owner: `HolonicsResearch.Compression.SymbolWord`; atlas `code.symbol-word-located-rings`.

/// The rings of the octet's word, in the order the face releases them. `agent-inferred`: the pairwise coprime lengths nearest
/// the cube root of the alphabet whose product covers it (5 * 7 * 9 = 315 >= 256), the premise read's word.
pub const RINGS: [u8; 3] = [5, 7, 9];

/// The boundary's alphabet: an octet.
pub const ALPHABET: usize = 256;

/// The word of an octet: its site on each ring.
pub const fn word(octet: u8) -> [u8; 3] {
    [octet % RINGS[0], octet % RINGS[1], octet % RINGS[2]]
}

/// The octet a whole word names, if it names one (315 words, 256 octets).
pub fn octet(w: [u8; 3]) -> Option<u8> {
    (0..=255u8).find(|&o| word(o) == w)
}

/// The sites of ring `j` that some octet still answers once the rings before it released `prefix`: a mask of `RINGS[j]` bits.
/// Ring 0 and ring 1 are always whole; ring 2 loses the one or two sites whose octet would pass 255.
pub fn open_sites(j: usize, prefix: &[u8]) -> u16 {
    let mut mask = 0u16;
    for o in 0..=255u8 {
        let w = word(o);
        if w[..j] == prefix[..j] {
            mask |= 1 << w[j];
        }
    }
    mask
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_octet_has_one_word_and_back() {
        for o in 0..=255u8 {
            assert_eq!(octet(word(o)), Some(o));
        }
        assert_eq!(open_sites(0, &[]), 0b1_1111);
        for a in 0..5 {
            assert_eq!(open_sites(1, &[a]), 0b111_1111);
        }
        let open: u32 = (0..5u8).flat_map(|a| (0..7u8).map(move |b| open_sites(2, &[a, b]).count_ones())).sum();
        assert_eq!(open, 256);
    }
}
