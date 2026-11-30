//! [definition; the lead, November 30, the run-time thread's point 5 of 06:10 UTC and the cross world's read of 06:56 UTC] **The symbol's
//! word at first order** (atlas `code.symbol-word-located-rings`): a symbol `u`'s row in each of the three encoding tables (`enc`, `before`,
//! `after`) is a series grouped by the rings its terms read, `E(u) = Σ_j F_j[r_j(u)] + … + F(u)`, and the engine held only its last term,
//! the free row `F(u)` (THE_ENGINE §11, the standing row "a symbol is a word"). This module holds the first-order terms: on each of a few
//! pairwise coprime rings of periods `m_j`, `m_j` rows of the table's width, a row shared by every symbol at its residue, so the tables'
//! three blocks hold `3 Σ_j m_j D` entries (periods 5, 7, 8 and 9: 29 rows a table, 2,520 addresses, 26 independent directions).
//!
//! Realization: the tables' entries hold the series' sum, so every forward on the host and the card reads them as it did; the first-order
//! rows are material laid last ([`crate::Constitution::word`]), read by no forward. A section's covector reaches them by the fold
//! `γ_j[r] = Σ_(u : r_j(u) = r) γ(u)` (the first-order change of the code under a shared row, Lean `Compression/SymbolWord`), they take
//! their own deposit on their own moments, and their step is added to the step of every symbol at their residue ([`unfold`]), so a row
//! moves by its own term and by each ring's shared term. Why: on the cross world at 1,000 sections a move carried to a set it was shown
//! on and never to one it was not (reverse on the capitals one item in 35, the lowercase none), with the free rows sharing nothing
//! (atlas `symbol.free-rows-partial-ring`); a move fixed on the span of the rows it moved is fixed on every symbol whose row the shared
//! terms span.
//!
//! The key: a symbol's residue on ring `j` is `u mod m_j`, its class's own index read on the ring (the codec's order: over printable text the
//! byte's value less 28, so a letter and its capital stand 32 apart), the opening key (`agent-inferred`: the
//! gene hands the form and may lift the opening key from the passage; atlas `unicity.gene-partial-key`), or a key the founding hands in
//! (`SymbolWord::key`: the run-time thread's read of November 30, that the byte's residues put a letter and its capital on one residue of
//! four and a key that carries cuts across the classes by likeness). Its location by deposition, a carry of `u`'s residue toward the `v`
//! whose `g_j(u, v) = Σ ⟨γ, F_j[v] − F_j[r_j(u)]⟩` descends (atlas `code.key-move-first-order`), is owed: this build holds the key fixed.
//!
//! The tables: the three encodings (`enc`, `before`, `after`, `D` wide), or with them the two moment tables (`moment_before`,
//! `moment_after`, `2 K` wide), which also hold a row a class (`SymbolWord::five`; the run-time thread's read of 07:58 UTC: a class's
//! private moment rows enter every opening and each tick's probe and value).

/// [definition; the lead, November 30] **A field's word**: its rings' periods, its first-order rows (table, ring, residue, column, laid last
/// in the material on the tables' grain), whether the rows are the word alone, whether it ties the moment tables too, and its key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolWord {
    pub periods: Vec<usize>,
    pub rows: Vec<i32>,
    /// [definition; the lead, November 30] Where set, **the rows are the word alone**: a table row takes no step of its own and moves only
    /// by its rings' terms, so it stays in their span (the run-time thread's point 5: a move fixed on symbols whose rows span the rings'
    /// terms is fixed on every symbol). Written as the word `pure` after the periods.
    pub pure: bool,
    /// [definition; the lead, November 30] The class tables the word ties: 3 (the encodings), 5 (and the two moment tables, written
    /// `five`) or 6 (and the unit bank's readout `R`, written `six`; the run-time thread's read of 09:10 UTC that `R` holds a move as the
    /// list of symbols it was shown writing, one free row a symbol).
    pub tables: usize,
    /// [definition; the lead, November 30] Each symbol's residue on each ring, `(A + 1) · J` numbers symbol by symbol, where the founding
    /// handed a key; `u mod m_j` where none. Written as a line `key …` after the rows.
    pub key: Option<Vec<usize>>,
}

impl SymbolWord {
    /// Symbol `u`'s residue on ring `j`.
    pub fn residue(&self, u: usize, j: usize) -> usize {
        residue(&self.periods, self.key.as_deref(), u, j)
    }
}

/// [definition; the lead, November 30] A class table a word ties: its first entry in the material, its width and its count of rows (the
/// encodings' and the moment tables' `A + 1`, the unit bank's readout's `A`).
pub type Table = (usize, usize, usize);

/// Symbol `u`'s residue on ring `j` under `key` (`u mod m_j` where none).
pub fn residue(periods: &[usize], key: Option<&[usize]>, u: usize, j: usize) -> usize {
    key.map_or(u % periods[j], |k| k[u * periods.len() + j])
}

/// The entries of a word on `periods` over tables of `widths`: `Σ_t Σ_j m_j w_t`.
pub fn word_len(periods: &[usize], widths: &[usize]) -> usize {
    periods.iter().sum::<usize>() * widths.iter().sum::<usize>()
}

/// The periods a word's rings may take: two or more, pairwise coprime, each at least two.
pub fn periods_lawful(periods: &[usize]) -> bool {
    let gcd = |mut a: usize, mut b: usize| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    periods.len() >= 2 && periods.iter().all(|&m| m >= 2) && periods.iter().enumerate().all(|(i, &a)| periods[i + 1..].iter().all(|&b| gcd(a, b) == 1))
}

/// A key's law: `(A + 1) · J` residues, each under its ring's period.
pub fn key_lawful(periods: &[usize], alphabet: usize, key: &[usize]) -> bool {
    key.len() == (alphabet + 1) * periods.len() && key.chunks(periods.len()).all(|k| k.iter().zip(periods).all(|(&r, &m)| r < m))
}

/// The entry of table `t`'s row on ring `j` at residue `r`, column `c`, inside the word's block (tables of `widths` in order).
fn at(periods: &[usize], widths: &[usize], t: usize, j: usize, r: usize, c: usize) -> usize {
    let per = periods.iter().sum::<usize>();
    let before: usize = periods[..j].iter().sum();
    per * widths[..t].iter().sum::<usize>() + (before + r) * widths[t] + c
}

/// **The fold**: each word entry's covector is the sum of the covectors of its table's rows at its residue, `γ_j[r] = Σ_(u : r_j(u) = r)
/// γ(u)`, written over `g[base..]` (`base` the word's start in the material, `tables` each table's start and width); the symbols are the
/// tables' rows.
pub fn fold(tables: &[Table], periods: &[usize], key: Option<&[usize]>, g: &mut [i128], base: usize) {
    let widths: Vec<usize> = tables.iter().map(|t| t.1).collect();
    g[base..base + word_len(periods, &widths)].fill(0);
    for (t, &(start, width, rows)) in tables.iter().enumerate() {
        for u in 0..rows {
            for j in 0..periods.len() {
                let r = residue(periods, key, u, j);
                for c in 0..width {
                    g[base + at(periods, &widths, t, j, r, c)] += g[start + u * width + c];
                }
            }
        }
    }
}

/// **The unfold**: each table row's step gains the steps of its rings' rows at its residues, `s(u) += Σ_j s_j[r_j(u)]`, so a row's
/// entry moves by the series' sum of its terms' steps.
pub fn unfold(tables: &[Table], periods: &[usize], key: Option<&[usize]>, step: &mut [i128], base: usize) {
    let widths: Vec<usize> = tables.iter().map(|t| t.1).collect();
    for (t, &(start, width, rows)) in tables.iter().enumerate() {
        for u in 0..rows {
            for c in 0..width {
                let shared: i128 = (0..periods.len()).map(|j| step[base + at(periods, &widths, t, j, residue(periods, key, u, j), c)]).sum();
                step[start + u * width + c] += shared;
            }
        }
    }
}

/// [definition; the lead, November 30] **The rows read onto the word**: in each table and column, the first-order terms that fit the rows
/// least in squares, found by backfitting in integers (each ring's term at a residue the nearest mean of the rows there less the other
/// rings' terms, ring after ring, until a sweep no longer lowers the residual's square), the rows then set to the terms' sum and the terms
/// returned as the word's rows. Also each table's power before and the power its rows keep (`Σ E²` and `Σ (Σ_j S_j)²`, on the tables' grain
/// squared). A founding that changes every face: the free rows' remainder `E − Σ_j S_j` leaves.
pub fn project(tables: &[Table], alphabet: usize, periods: &[usize], key: Option<&[usize]>, theta: &mut [i32]) -> (Vec<i32>, Vec<(i128, i128)>) {
    let widths: Vec<usize> = tables.iter().map(|t| t.1).collect();
    let mut rows = vec![0i32; word_len(periods, &widths)];
    let mut powers = Vec::new();
    let div_nearest = |a: i128, b: i128| if a >= 0 { (2 * a + b) / (2 * b) } else { -((-2 * a + b) / (2 * b)) };
    for (t, &(start, width, rows_of)) in tables.iter().enumerate() {
        let members: Vec<Vec<Vec<usize>>> = (0..periods.len()).map(|j| (0..periods[j]).map(|r| (0..rows_of.min(alphabet + 1)).filter(|&u| residue(periods, key, u, j) == r).collect()).collect()).collect();
        let (mut before, mut kept) = (0i128, 0i128);
        for c in 0..width {
            let e: Vec<i128> = (0..rows_of).map(|u| i128::from(theta[start + u * width + c])).collect();
            let mut terms: Vec<Vec<i128>> = periods.iter().map(|&m| vec![0i128; m]).collect();
            let fit = |terms: &[Vec<i128>], u: usize| -> i128 { (0..periods.len()).map(|j| terms[j][residue(periods, key, u, j)]).sum() };
            let residual = |terms: &[Vec<i128>]| -> i128 { (0..rows_of).map(|u| (e[u] - fit(terms, u)).pow(2)).sum() };
            let mut last = residual(&terms);
            loop {
                for (j, &m) in periods.iter().enumerate() {
                    for r in 0..m {
                        let us = &members[j][r];
                        if us.is_empty() {
                            continue;
                        }
                        let target: i128 = us.iter().map(|&u| e[u] - (fit(&terms, u) - terms[j][r])).sum();
                        terms[j][r] = div_nearest(target, us.len() as i128);
                    }
                }
                let now = residual(&terms);
                if now >= last {
                    break;
                }
                last = now;
            }
            for u in 0..rows_of {
                let f = fit(&terms, u);
                before += e[u] * e[u];
                kept += f * f;
                theta[start + u * width + c] = i32::try_from(f).unwrap_or(if f < 0 { i32::MIN } else { i32::MAX });
            }
            for (j, &m) in periods.iter().enumerate() {
                for r in 0..m {
                    rows[at(periods, &widths, t, j, r, c)] = i32::try_from(terms[j][r]).unwrap_or(0);
                }
            }
        }
        powers.push((before, kept));
    }
    (rows, powers)
}

/// [definition; the lead, November 30, the run-time thread's read that a key that carries cuts across the classes by likeness] **A key
/// located from the rows**: from `u mod m_j`, each symbol takes, ring after ring, the residue at which its rows (every table and column,
/// less the other rings' terms) stand nearest that ring's terms, the terms are refitted ([`project`]'s backfitting, on a copy), and the
/// sweeps go on while the rows' residual square falls; the key of the least residual is returned with that residual and the residual
/// under `u mod m_j`. A founding's opening key lifted from the state's own rows (`agent-inferred`: the gene's clause), never a reading's
/// law: the field's own location of a key by deposition is owed.
pub fn locate_key(tables: &[Table], alphabet: usize, periods: &[usize], theta: &[i32]) -> (Vec<usize>, i128, i128) {
    let j_count = periods.len();
    let symbols = alphabet + 1;
    let mut key: Vec<usize> = (0..symbols).flat_map(|u| periods.iter().map(move |&m| u % m)).collect();
    let residual_of = |key: &[usize]| -> (i128, Vec<i32>) {
        let mut copy = theta.to_vec();
        let (rows, _) = project(tables, alphabet, periods, Some(key), &mut copy);
        let residual: i128 = tables.iter().map(|&(start, width, rows)| (start..start + rows * width).map(|i| (i128::from(theta[i]) - i128::from(copy[i])).pow(2)).sum::<i128>()).sum();
        (residual, rows)
    };
    let widths: Vec<usize> = tables.iter().map(|t| t.1).collect();
    let (opening, _) = residual_of(&key);
    let (mut best, mut best_key) = (opening, key.clone());
    loop {
        let (now, rows) = residual_of(&key);
        if now < best {
            (best, best_key) = (now, key.clone());
        } else if key != best_key {
            break;
        }
        let mut moved = 0usize;
        for j in 0..j_count {
            for u in 0..symbols {
                let mut cost = vec![0i128; periods[j]];
                for (t, &(start, width, rows_of)) in tables.iter().enumerate().filter(|(_, tb)| u < tb.2) {
                    let _ = rows_of;
                    for c in 0..width {
                        let other: i128 = (0..j_count).filter(|&k| k != j).map(|k| i128::from(rows[at(periods, &widths, t, k, key[u * j_count + k], c)])).sum();
                        let left = i128::from(theta[start + u * width + c]) - other;
                        for (r, slot) in cost.iter_mut().enumerate() {
                            *slot += (left - i128::from(rows[at(periods, &widths, t, j, r, c)])).pow(2);
                        }
                    }
                }
                let r = (0..periods[j]).min_by_key(|&r| cost[r]).unwrap_or(0);
                if r != key[u * j_count + j] {
                    key[u * j_count + j] = r;
                    moved += 1;
                }
            }
        }
        if moved == 0 {
            break;
        }
    }
    (best_key, best, opening)
}

/// [definition; the lead, November 30, the likeness key's read on the cross state (every digit on one address)] **A key that is a code,
/// located from the rows**: the first `distinct` classes (the codec's met classes, laid first) each hold an address `(r_1, …, r_J)` no other
/// of them holds, the rest take the address their rows stand nearest. From `u mod m_j` (a code for `u < Π m_j`), the terms are fitted
/// ([`project`] on a copy), every class is costed at every address (`‖fit_a‖² − 2 ⟨E(u), fit_a⟩` over every table and column), the
/// distinct classes take addresses cheapest pair first with no address taken twice, and the sweeps go on while the residual square falls;
/// the key of the least residual is returned with that residual and the opening's. Refused (`None`) where the rings hold fewer addresses
/// than `distinct`. A founding's opening key (`agent-inferred`, the gene's clause and the atlas row's code length); its location by
/// deposition is owed.
pub fn locate_code(tables: &[Table], alphabet: usize, periods: &[usize], theta: &[i32], distinct: usize) -> Option<(Vec<usize>, i128, i128)> {
    let addresses: usize = periods.iter().product();
    let (j_count, symbols) = (periods.len(), alphabet + 1);
    if distinct > addresses || distinct > symbols {
        return None;
    }
    let widths: Vec<usize> = tables.iter().map(|t| t.1).collect();
    let address = |a: usize| -> Vec<usize> { periods.iter().map(|&m| a % m).collect() };
    let mut key: Vec<usize> = (0..symbols).flat_map(|u| periods.iter().map(move |&m| u % m)).collect();
    let fitted = |key: &[usize]| -> (i128, Vec<i32>) {
        let mut copy = theta.to_vec();
        let (rows, _) = project(tables, alphabet, periods, Some(key), &mut copy);
        let residual: i128 = tables.iter().map(|&(start, width, rows)| (start..start + rows * width).map(|i| (i128::from(theta[i]) - i128::from(copy[i])).pow(2)).sum::<i128>()).sum();
        (residual, rows)
    };
    let (opening, _) = fitted(&key);
    let (mut best, mut best_key) = (opening, key.clone());
    loop {
        let (now, rows) = fitted(&key);
        if now < best {
            (best, best_key) = (now, key.clone());
        } else if key != best_key {
            break;
        }
        // each address's fitted row over every table and column, and its square
        let mut fits: Vec<Vec<i128>> = Vec::with_capacity(addresses);
        for a in 0..addresses {
            let r = address(a);
            let mut f = Vec::new();
            for (t, &(_, width, _)) in tables.iter().enumerate() {
                for c in 0..width {
                    f.push((0..j_count).map(|j| i128::from(rows[at(periods, &widths, t, j, r[j], c)])).sum::<i128>());
                }
            }
            fits.push(f);
        }
        let square: Vec<i128> = fits.iter().map(|f| f.iter().map(|v| v * v).sum()).collect();
        let row_of = |u: usize| -> Vec<i128> { tables.iter().flat_map(|&(start, width, rows)| (0..width).map(move |c| if u < rows { i128::from(theta[start + u * width + c]) } else { 0 })).collect() };
        let cost: Vec<Vec<i128>> = (0..symbols).map(|u| {
            let e = row_of(u);
            (0..addresses).map(|a| square[a] - 2 * e.iter().zip(&fits[a]).map(|(x, y)| x * y).sum::<i128>()).collect()
        }).collect();
        let mut next = key.clone();
        let mut pairs: Vec<(i128, usize, usize)> = (0..distinct).flat_map(|u| cost[u].iter().enumerate().map(move |(a, &c)| (c, u, a))).collect();
        pairs.sort_unstable();
        let (mut held, mut placed) = (vec![false; addresses], vec![false; distinct]);
        for (_, u, a) in pairs {
            if !placed[u] && !held[a] {
                (placed[u], held[a]) = (true, true);
                next[u * j_count..(u + 1) * j_count].copy_from_slice(&address(a));
            }
        }
        for u in distinct..symbols {
            let a = (0..addresses).min_by_key(|&a| cost[u][a]).unwrap_or(0);
            next[u * j_count..(u + 1) * j_count].copy_from_slice(&address(a));
        }
        if next == key {
            break;
        }
        key = next;
    }
    Some((best_key, best, opening))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [definition; the lead, November 30] The fold is the unfold's transpose: `⟨fold γ, s⟩ = ⟨γ, unfold s⟩` over the tables, so the
    /// first-order price of the word's step is the price of the rows' added step; the periods' law refuses a common factor.
    #[test]
    fn the_fold_is_the_unfolds_transpose_and_the_periods_are_coprime() {
        assert!(periods_lawful(&[5, 7, 8, 9]) && !periods_lawful(&[4, 6]) && !periods_lawful(&[5]) && !periods_lawful(&[1, 2]));
        assert_eq!(word_len(&[5, 7, 8, 9], &[224, 224, 224]), 3 * 29 * 224);
        assert!(key_lawful(&[2, 3], 1, &[1, 2, 0, 0]) && !key_lawful(&[2, 3], 1, &[2, 0, 0, 0]) && !key_lawful(&[2, 3], 1, &[0, 0]));
        let (a, w, periods) = (11usize, 3usize, [2usize, 3]);
        let layout = [(0, w, a + 1), ((a + 1) * w, w, a + 1), (2 * (a + 1) * w, w, a + 1)];
        let base = 3 * (a + 1) * w;
        let n = base + word_len(&periods, &[w, w, w]);
        let mut k = 0u64;
        let mut draw = || {
            k += 1;
            (crate::passage::mix(0x5EED, k) % 2001) as i128 - 1000
        };
        let mut g: Vec<i128> = (0..n).map(|_| draw()).collect();
        let s: Vec<i128> = (0..n).map(|i| if i >= base { draw() } else { 0 }).collect();
        let g_rows = g.clone();
        fold(&layout, &periods, None, &mut g, base);
        let mut unfolded = s.clone();
        unfold(&layout, &periods, None, &mut unfolded, base);
        let left: i128 = (base..n).map(|i| g[i] * s[i]).sum();
        let right: i128 = (0..base).map(|i| g_rows[i] * unfolded[i]).sum();
        assert_eq!(left, right);
        // a row at residue (1, 2) on rings (2, 3): symbol 5
        // A key located from rows a planted key wrote, scrambled by the opening key's order, fits them at least as well as `u mod m`.
        let planted: Vec<usize> = (0..=a).flat_map(|u| [(u * 7 + 1) % 2, (u * 5 + 2) % 3]).collect();
        let mut theta = vec![0i32; base];
        let terms: Vec<i32> = (0..word_len(&periods, &[w, w, w])).map(|i| (crate::passage::mix(0xBEEF, i as u64) % 2001) as i32 - 1000).collect();
        for (t, &(start, width, _)) in layout.iter().enumerate() {
            for u in 0..=a {
                for c in 0..width {
                    theta[start + u * width + c] = (0..2).map(|j| terms[at(&periods, &[w, w, w], t, j, planted[u * 2 + j], c)]).sum();
                }
            }
        }
        let (found, residual, opening) = locate_key(&layout, a, &periods, &theta);
        assert!(key_lawful(&periods, a, &found) && residual <= opening, "{residual} against {opening}");
        // as a code: the first six symbols on six distinct addresses of six, and more than the rings hold refused
        let (coded, residual, opening) = locate_code(&layout, a, &periods, &theta, 6).unwrap();
        let held: std::collections::BTreeSet<&[usize]> = coded.chunks(2).take(6).collect();
        assert!(key_lawful(&periods, a, &coded) && held.len() == 6 && residual <= opening);
        assert!(locate_code(&layout, a, &periods, &theta, 7).is_none());
        assert_eq!(unfolded[layout[1].0 + 5 * w + 1], s[base + at(&periods, &[w, w, w], 1, 0, 1, 1)] + s[base + at(&periods, &[w, w, w], 1, 1, 2, 1)]);
    }
}
