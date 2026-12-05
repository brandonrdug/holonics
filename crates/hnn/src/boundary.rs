//! The boundary: octets in and out, each named by a word of sites on coprime rings.
//!
//! A unit at level 0 is an octet, read as a number on its helix: its leading digit (the winding, `octet / 32`, its eighth of the
//! alphabet) and then its trailing faces, its residues on two coprime rings, which name it inside its eighth (35 >= 32, the Chinese
//! remainder). The face releases the word ring by ring in this order, and each ring's face reads the sites already released (the
//! premise read of December 5: read apart the rings nearly double the code; released in order they read under one class of 256).
//! The leading digit comes first because it is the digit the code compares at every place: with residues alone (5, 7, 9) every
//! class of the first two rings held text and other octets alike, and the face's split between them under the classes that did not
//! arrive was never compared, which is where her writes left their prompt (the level's record of December 5, §24). Nothing here
//! knows what kind of stream the octets carry.
//!
//! Lean owner: `HolonicsResearch.Compression.SymbolWord`; atlas `code.symbol-word-located-rings`.

/// The rings of the octet's word, in the order the face releases them: its leading digit's eight values, then its residues on 5
/// and 7. `agent-inferred`: the leading digit as coarse as leaves two coprime rings whose product covers its span (5 * 7 = 35 >= 32).
pub const RINGS: [u8; 3] = [8, 5, 7];

/// The boundary's alphabet: an octet.
pub const ALPHABET: usize = 256;

/// The span of one leading digit: the octets that share it.
pub const SPAN: u8 = (ALPHABET / RINGS[0] as usize) as u8;

/// The word of an octet: its leading digit, then its residues.
pub const fn word(octet: u8) -> [u8; 3] {
    [octet / SPAN, octet % RINGS[1], octet % RINGS[2]]
}

/// The octet a whole word names, if it names one (280 words, 256 octets).
pub fn octet(w: [u8; 3]) -> Option<u8> {
    (0..=255u8).find(|&o| word(o) == w)
}

/// The sites of ring `j` that some octet still answers once the rings before it released `prefix`: a mask of `RINGS[j]` bits.
/// Ring 0 and ring 1 are always whole; ring 2 keeps the residues on 7 of the octets in the leading digit's span that share the
/// residue on 5.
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
        assert_eq!(open_sites(0, &[]), 0b1111_1111);
        for a in 0..8 {
            assert_eq!(open_sites(1, &[a]), 0b1_1111);
        }
        let open: u32 = (0..8u8).flat_map(|a| (0..5u8).map(move |b| open_sites(2, &[a, b]).count_ones())).sum();
        assert_eq!(open, 256);
    }
}
