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
//! The key: a symbol's residue on ring `j` is `u mod m_j`, the byte's own digit read on the ring, the opening key (`agent-inferred`: the
//! gene hands the form and may lift the opening key from the passage; atlas `unicity.gene-partial-key`). Its location by deposition, a
//! carry of `u`'s residue toward the `v` whose `g_j(u, v) = Σ ⟨γ, F_j[v] − F_j[r_j(u)]⟩` descends (atlas `code.key-move-first-order`), is
//! owed: this build holds the key fixed.

/// [definition; the lead, November 30] **A field's word**: its rings' periods and its first-order rows, `3 Σ_j m_j D` entries laid last in
/// the material (table, ring, residue, column), on the tables' grain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolWord {
    pub periods: Vec<usize>,
    pub rows: Vec<i32>,
    /// [definition; the lead, November 30] Where set, **the rows are the word alone**: a table row takes no step of its own and moves only
    /// by its rings' terms, so it stays in their span (the run-time thread's point 5: a move fixed on symbols whose rows span the rings'
    /// terms is fixed on every symbol). Written as the word `pure` after the periods.
    pub pure: bool,
}

/// The three encoding tables a word's rows stand beside: `enc`, `before` and `after`, in that order.
pub const TABLES: usize = 3;

/// The entries of a word on `periods` over tables of `width`: `3 Σ_j m_j D`.
pub fn word_len(periods: &[usize], width: usize) -> usize {
    TABLES * periods.iter().sum::<usize>() * width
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

/// The entry of table `t`'s row on ring `j` at residue `r`, column `c`, inside the word's block.
fn at(periods: &[usize], width: usize, t: usize, j: usize, r: usize, c: usize) -> usize {
    let per = periods.iter().sum::<usize>();
    let before: usize = periods[..j].iter().sum();
    ((t * per + before + r) * width) + c
}

/// **The fold**: each word entry's covector is the sum of the covectors of its table's rows at its residue, `γ_j[r] = Σ_(u : u mod m_j = r)
/// γ(u)`, written over `g[base..]` (`base` the word's start in the material, `tables` the tables' starts); the symbols are the tables'
/// `alphabet + 1` rows.
pub fn fold(tables: [usize; TABLES], alphabet: usize, width: usize, periods: &[usize], g: &mut [i128], base: usize) {
    g[base..base + word_len(periods, width)].fill(0);
    for (t, start) in tables.into_iter().enumerate() {
        for u in 0..=alphabet {
            for (j, &m) in periods.iter().enumerate() {
                let r = u % m;
                for c in 0..width {
                    g[base + at(periods, width, t, j, r, c)] += g[start + u * width + c];
                }
            }
        }
    }
}

/// **The unfold**: each table row's step gains the steps of its rings' rows at its residues, `s(u) += Σ_j s_j[u mod m_j]`, so a row's
/// entry moves by the series' sum of its terms' steps.
pub fn unfold(tables: [usize; TABLES], alphabet: usize, width: usize, periods: &[usize], step: &mut [i128], base: usize) {
    for (t, start) in tables.into_iter().enumerate() {
        for u in 0..=alphabet {
            for c in 0..width {
                let shared: i128 = periods.iter().enumerate().map(|(j, &m)| step[base + at(periods, width, t, j, u % m, c)]).sum();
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
pub fn project(tables: [usize; TABLES], alphabet: usize, width: usize, periods: &[usize], theta: &mut [i32]) -> (Vec<i32>, Vec<(i128, i128)>) {
    let mut rows = vec![0i32; word_len(periods, width)];
    let mut powers = Vec::new();
    let div_nearest = |a: i128, b: i128| if a >= 0 { (2 * a + b) / (2 * b) } else { -((-2 * a + b) / (2 * b)) };
    for (t, start) in tables.into_iter().enumerate() {
        let (mut before, mut kept) = (0i128, 0i128);
        for c in 0..width {
            let e: Vec<i128> = (0..=alphabet).map(|u| i128::from(theta[start + u * width + c])).collect();
            let mut terms: Vec<Vec<i128>> = periods.iter().map(|&m| vec![0i128; m]).collect();
            let fit = |terms: &[Vec<i128>], u: usize| -> i128 { periods.iter().enumerate().map(|(j, &m)| terms[j][u % m]).sum() };
            let residual = |terms: &[Vec<i128>]| -> i128 { (0..=alphabet).map(|u| (e[u] - fit(terms, u)).pow(2)).sum() };
            let mut last = residual(&terms);
            loop {
                for (j, &m) in periods.iter().enumerate() {
                    for r in 0..m {
                        let members: Vec<usize> = (r..=alphabet).step_by(m).collect();
                        if members.is_empty() {
                            continue;
                        }
                        let target: i128 = members.iter().map(|&u| e[u] - (fit(&terms, u) - terms[j][r])).sum();
                        terms[j][r] = div_nearest(target, members.len() as i128);
                    }
                }
                let now = residual(&terms);
                if now >= last {
                    break;
                }
                last = now;
            }
            for u in 0..=alphabet {
                let f = fit(&terms, u);
                before += e[u] * e[u];
                kept += f * f;
                theta[start + u * width + c] = i32::try_from(f).unwrap_or(if f < 0 { i32::MIN } else { i32::MAX });
            }
            for (j, &m) in periods.iter().enumerate() {
                for r in 0..m {
                    rows[at(periods, width, t, j, r, c)] = i32::try_from(terms[j][r]).unwrap_or(0);
                }
            }
        }
        powers.push((before, kept));
    }
    (rows, powers)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [definition; the lead, November 30] The fold is the unfold's transpose: `⟨fold γ, s⟩ = ⟨γ, unfold s⟩` over the tables, so the
    /// first-order price of the word's step is the price of the rows' added step; the periods' law refuses a common factor.
    #[test]
    fn the_fold_is_the_unfolds_transpose_and_the_periods_are_coprime() {
        assert!(periods_lawful(&[5, 7, 8, 9]) && !periods_lawful(&[4, 6]) && !periods_lawful(&[5]) && !periods_lawful(&[1, 2]));
        assert_eq!(word_len(&[5, 7, 8, 9], 224), 3 * 29 * 224);
        let (a, w, periods) = (11usize, 3usize, [2usize, 3]);
        let layout = [0, (a + 1) * w, 2 * (a + 1) * w];
        let base = 3 * (a + 1) * w;
        let n = base + word_len(&periods, w);
        let mut k = 0u64;
        let mut draw = || {
            k += 1;
            (crate::passage::mix(0x5EED, k) % 2001) as i128 - 1000
        };
        let mut g: Vec<i128> = (0..n).map(|_| draw()).collect();
        let s: Vec<i128> = (0..n).map(|i| if i >= base { draw() } else { 0 }).collect();
        let g_rows = g.clone();
        fold(layout, a, w, &periods, &mut g, base);
        let mut unfolded = s.clone();
        unfold(layout, a, w, &periods, &mut unfolded, base);
        let left: i128 = (base..n).map(|i| g[i] * s[i]).sum();
        let right: i128 = (0..base).map(|i| g_rows[i] * unfolded[i]).sum();
        assert_eq!(left, right);
        // a row at residue (1, 2) on rings (2, 3): symbol 5
        assert_eq!(unfolded[layout[1] + 5 * w + 1], s[base + at(&periods, w, 1, 0, 1, 1)] + s[base + at(&periods, w, 1, 1, 2, 1)]);
    }
}
