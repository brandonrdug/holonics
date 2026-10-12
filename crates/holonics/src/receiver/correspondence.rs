//! **The monotone correspondence of an emitted strand with an observed strand** (R6's M8 evaluation
//! reading; Refs #73 #62).
//!
//! [definition; agent-inferred, October 12; R6 "Clocks and correspondence"] A receiver's emitted
//! strand `e` (its committed releases, in emission order) and an observed strand `o` (the transcript)
//! are read against each other under every monotone correspondence: a pairing of some positions of `e`
//! with some positions of `o`, order preserved on both sides. A paired position is a **match** when
//! the two symbols agree and a **substitution** otherwise; an unpaired emitted position is an
//! **insertion** and an unpaired observed position a **deletion** (a held region emits nothing, so a
//! character it never released is a deletion). The reading is the exact **edit fibre**: the least
//! number of defects `S + I + D` over every monotone correspondence, and every split of that least
//! number that some correspondence attains.
//!
//! [proved-derived] Every correspondence has `M + S + I = |e|` and `M + S + D = |o|`, so
//! `I − D = |e| − |o|` is fixed and the split at a given total is determined by its substitutions
//! `S`: `I = (T − S + Δ)/2`, `D = (T − S − Δ)/2`, `M = |o| − S − D`, with `T` the total and
//! `Δ = |e| − |o|`. The fibre is therefore the set of attainable `S` at the least total, read by one
//! exact recursion over prefixes (the alignment lattice of Lean `Transport/DeletionReceiver`'s
//! embeddings, with substitutions and insertions joined to its deletions). Ties among least
//! correspondences stay plural: no canonical path is chosen.
//!
//! This is an evaluation reading at the exterior: it decides nothing for the field and enters no
//! comparison or deposit. Its counts are reported as their series, never collapsed into one rate.
//! Lean: the recursion's minimality over monotone correspondences is owed (#62).

use std::collections::BTreeSet;

/// One split of a correspondence's positions: matches, substitutions, insertions (emitted, unpaired)
/// and deletions (observed, unpaired).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EditSplit {
    pub matches: usize,
    pub substitutions: usize,
    pub insertions: usize,
    pub deletions: usize,
}

impl EditSplit {
    /// `S + I + D`.
    pub fn defects(&self) -> usize {
        self.substitutions + self.insertions + self.deletions
    }
}

/// **The edit fibre** of an emitted strand against an observed strand: the least number of defects
/// over every monotone correspondence, and every split of it some least correspondence attains.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EditFibre {
    pub emitted: usize,
    pub observed: usize,
    pub least: usize,
    pub splits: BTreeSet<EditSplit>,
}

/// **Read the edit fibre** of `emitted` against `observed` (module header). Exact; `O(|e|·|o|)` cells,
/// each holding its least total and the substitution counts that attain it.
pub fn edit_fibre<T: Eq>(emitted: &[T], observed: &[T]) -> EditFibre {
    let (n, m) = (emitted.len(), observed.len());
    // Per prefix pair (i, j): the least defects relating e[..i] with o[..j], and the substitution
    // counts its least correspondences attain. One row is kept beside the one it is built from.
    let mut previous: Vec<(usize, BTreeSet<usize>)> = (0..=m).map(|j| (j, BTreeSet::from([0]))).collect();
    for i in 1..=n {
        let mut row: Vec<(usize, BTreeSet<usize>)> = Vec::with_capacity(m + 1);
        row.push((i, BTreeSet::from([0])));
        for j in 1..=m {
            let pair = if emitted[i - 1] == observed[j - 1] { 0 } else { 1 };
            let candidates = [
                // e[i−1] paired with o[j−1]: a match or a substitution.
                (previous[j - 1].0 + pair, &previous[j - 1].1, pair),
                // e[i−1] unpaired: an insertion.
                (previous[j].0 + 1, &previous[j].1, 0),
                // o[j−1] unpaired: a deletion.
                (row[j - 1].0 + 1, &row[j - 1].1, 0),
            ];
            let least = candidates.iter().map(|(t, _, _)| *t).min().expect("three candidates");
            let mut substitutions = BTreeSet::new();
            for (total, set, added) in candidates {
                if total == least {
                    substitutions.extend(set.iter().map(|s| s + added));
                }
            }
            row.push((least, substitutions));
        }
        previous = row;
    }
    let (least, substitutions) = previous.swap_remove(m);
    let splits = substitutions
        .into_iter()
        .map(|s| {
            // I − D = n − m and S + I + D = least, so 2I = least − S + n − m and 2D = least − S − n + m.
            let insertions = (least + n - s - m) / 2;
            let deletions = least - s - insertions;
            EditSplit {
                matches: m - s - deletions,
                substitutions: s,
                insertions,
                deletions,
            }
        })
        .collect();
    EditFibre {
        emitted: n,
        observed: m,
        least,
        splits,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every monotone correspondence of two short strands, enumerated directly: the least defects
    /// and the splits attaining it.
    fn enumerated(e: &[u8], o: &[u8]) -> (usize, BTreeSet<EditSplit>) {
        fn walk(e: &[u8], o: &[u8], split: EditSplit, out: &mut Vec<EditSplit>) {
            match (e.split_first(), o.split_first()) {
                (None, None) => out.push(split),
                _ => {
                    if let (Some((a, er)), Some((b, or))) = (e.split_first(), o.split_first()) {
                        let mut s = split;
                        if a == b { s.matches += 1 } else { s.substitutions += 1 }
                        walk(er, or, s, out);
                    }
                    if let Some((_, er)) = e.split_first() {
                        walk(er, o, EditSplit { insertions: split.insertions + 1, ..split }, out);
                    }
                    if let Some((_, or)) = o.split_first() {
                        walk(e, or, EditSplit { deletions: split.deletions + 1, ..split }, out);
                    }
                }
            }
        }
        let mut all = Vec::new();
        walk(e, o, EditSplit { matches: 0, substitutions: 0, insertions: 0, deletions: 0 }, &mut all);
        let least = all.iter().map(EditSplit::defects).min().unwrap();
        (least, all.into_iter().filter(|s| s.defects() == least).collect())
    }

    /// **The recursion reads every monotone correspondence's least defects and its whole split fibre**:
    /// against direct enumeration on every pair of strands over a three-symbol alphabet up to length
    /// four, and on the declared cases (an empty emission is all deletions; a tie keeps both splits).
    #[test]
    fn the_edit_fibre_is_the_least_over_every_monotone_correspondence() {
        let mut strands: Vec<Vec<u8>> = vec![Vec::new()];
        for length in 1..=4 {
            let mut next = Vec::new();
            for s in strands.iter().filter(|s| s.len() == length - 1) {
                for c in 0..3u8 {
                    let mut t = s.clone();
                    t.push(c);
                    next.push(t);
                }
            }
            strands.extend(next);
        }
        let mut compared = 0;
        for e in &strands {
            for o in &strands {
                let fibre = edit_fibre(e, o);
                let (least, splits) = enumerated(e, o);
                assert_eq!((fibre.least, &fibre.splits), (least, &splits), "e {e:?} o {o:?}");
                compared += 1;
            }
        }
        assert_eq!(compared, 121 * 121);
        // A held utterance that emitted nothing: every observed character is a deletion.
        let empty = edit_fibre::<u8>(&[], &[1, 2, 3]);
        assert_eq!(empty.least, 3);
        assert_eq!(empty.splits, BTreeSet::from([EditSplit { matches: 0, substitutions: 0, insertions: 0, deletions: 3 }]));
        // "ab" against "ba": two substitutions, or one match with an insertion and a deletion.
        let tie = edit_fibre(b"ab", b"ba");
        assert_eq!(tie.least, 2);
        assert_eq!(
            tie.splits,
            BTreeSet::from([
                EditSplit { matches: 0, substitutions: 2, insertions: 0, deletions: 0 },
                EditSplit { matches: 1, substitutions: 0, insertions: 1, deletions: 1 },
            ])
        );
    }
}
