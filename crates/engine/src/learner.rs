//! **A section: read, return, deposit.**
//!
//! a section's regions read on the card, their covector returned and deposited; the learner's state is its constitution, its
//! moments, its rates and the pass's place (`StorePass`)
//!
//! Kind: chain over the sections. Kernels: the realization's (above).
//! Lean: `Foundation/Standing`.
//! Atlas: `tower.field-completion-covector`, `tower.field-deposit`, `tower.field-own-states`, `tower.field-step-price`, `tower.store-stretch-cut`,
//! `tower.store-frontier-state`.
//! Records: `2026-11-01_THE_PROBLEM_IS_ONE_FIELD…`, `2026-11-15_THE_OWN_STATES…`. The derivations' history is in the records; the items below keep
//! their reasons.

#[allow(unused_imports)]
use crate::field::*;
#[allow(unused_imports)]
use rayon::prelude::*;

/// [measurement; theory, November 13, P58 item 4] **The deposit's parts on the host**, summed over every section a process realizes (ns; a
/// reading, no state changes), in the order [`Learner::section_realized`] runs them ([`SECTION_PART_NAMES`]).
pub static SECTION_PARTS: [std::sync::atomic::AtomicU64; 15] = [const { std::sync::atomic::AtomicU64::new(0) }; 15];

/// [measurement; P58 item 4] The names of [`SECTION_PARTS`], with the whole-layout passes each makes over the constitution's entries.
pub const SECTION_PART_NAMES: [&str; 15] = [
    "read_and_return",
    "compared_and_code",
    "covector_clone",
    "transfer_price",
    "entry_rates",
    "external_step",
    "external_price",
    "covector_grains",
    "deposit_pass",
    "step",
    "step_price",
    "reading_parts",
    "parts_price",
    "stepped",
    "rest",
];

/// A deposited step held for the next regions' read: the proposed step on each family's grain and
/// the halvings it stood at. The material before it is the material less nothing: the deposit
/// subtracted `release(step, halvings)` from each entry, so adding it back restores every bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HeldStep {
    pub(crate) step: Vec<i128>,
    pub(crate) halvings: u32,
}

/// Each unresolved site's face read at its class, the faces the section's code and the held read compare.
/// [definition; agent-inferred, November 3, §16.24] **A section's compared reading**: each open site's face at its
/// class before its region's port (`(mass, total)`), and the ports' coupling codes summed on `2^(−20)` bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Compared {
    pub(crate) pairs: Vec<(u128, u128)>,
    pub(crate) coupled: i64,
    pub(crate) ported: bool,
}

/// [realization; theory, November 13, P58 item 3] Each region's faces read at their classes, `(m_c, T)` where a site carries a face.
pub fn faces_at_class(faces: &[Vec<Option<TowerFace>>], regions: &[Region]) -> Vec<Vec<Option<(u128, u128)>>> {
    // [the lead, November 23] A passage read by two streams is read at its targets ([`Region::targets`]), none at a place not compared.
    faces.iter().zip(regions).map(|(f, r)| f.iter().zip(r.targets.unwrap_or(r.classes)).map(|(face, &c)| face.as_ref().filter(|_| c != UNCOMPARED).map(|face| (face.masses[c], face.total))).collect()).collect()
}

/// [`compared`] from the faces read at their classes ([`faces_at_class`]), where no region has a port: the same pairs.
pub(crate) fn compared_at_class(at_class: &[Vec<Option<(u128, u128)>>], regions: &[Region]) -> Result<Compared> {
    if at_class.len() != regions.len() || regions.iter().any(|r| r.port.is_some()) {
        return refuse("faces at their classes are compared one row a region, with no port");
    }
    // A place read and not compared ([`UNCOMPARED`]) counts in no code.
    let compared_at = |r: &Region, t: usize| r.targets.is_none_or(|tg| tg[t] != UNCOMPARED);
    Ok(Compared { pairs: at_class.iter().zip(regions).flat_map(|(f, r)| f.iter().take(r.classes.len()).enumerate().filter(move |&(t, _)| compared_at(r, t)).filter_map(|(_, p)| *p)).collect(), coupled: 0, ported: false })
}

pub(crate) fn compared(faces: &[Vec<Option<TowerFace>>], regions: &[Region]) -> Result<Compared> {
    let mut out = Compared { pairs: Vec::new(), coupled: 0, ported: false };
    for (f, r) in faces.iter().zip(regions) {
        let end = r.port.map_or(r.classes.len(), |p| p.start);
        out.pairs.extend(f.iter().zip(r.targets.unwrap_or(r.classes)).take(end).filter(|(_, c)| **c != UNCOMPARED).filter_map(|(face, &c)| face.as_ref().map(|face| (face.masses[c], face.total))));
        if let Some(port) = r.port {
            out.coupled += port_code(f, &port)?;
            out.ported = true;
        }
    }
    Ok(out)
}

/// Each region's run of compared sites before its port and its weight in the joint code, `(K, m, K)`
/// ([`Region::weight`], §16.23), in the order [`compared`] reads them.
/// [the lead, November 18] A passage read by two streams ([`Region::strand`]) compares every place past its first at weight one: its
/// compared places are its domain.
pub(crate) fn spans_of(regions: &[Region]) -> Vec<(usize, u64, u64)> {
    regions
        .iter()
        .map(|r| {
            if r.strand {
                // [the lead, November 23] Its places past the first that are compared ([`UNCOMPARED`]).
                let places = (1..r.classes.len()).filter(|&t| r.targets.is_none_or(|tg| tg[t] != UNCOMPARED)).count();
                return (places, places as u64, places as u64);
            }
            let (m, k) = r.weight();
            (r.unresolved[..r.port.map_or(r.unresolved.len(), |p| p.start)].iter().filter(|&&u| u).count(), m, k)
        })
        .collect()
}

/// Whether `new` codes strictly fewer bits than `old`. Where a port is read, its coupling code has no product form, so
/// the decision is the codes' on their grain (`2^(−20)` bits, §16.24); otherwise it is the held read's weighed comparison.
pub(crate) fn fewer(old: &Compared, new: &Compared, spans: &[(usize, u64, u64)]) -> bool {
    if old.ported || new.ported {
        code_of(new, spans) < code_of(old, spans)
    } else {
        fewer_bits_weighed(&old.pairs, &new.pairs, spans)
    }
}

/// [measurement; agent-inferred, November 4, §16.41] **A step's first-order change of the code it was fit on**: `Σ_i g_i Δθ_i`
/// with `Δθ = −step` at its full size and `g` the section's covector as its return gives it, on the codes' `2^(−20)` bits, a
/// unit of `g Δθ` standing at `2^(−(40 + grain − 20))` bits on the material's families and `2^(−(24 + grain − 20))` on the
/// faces' (the covector's grains, as `covector_matches_the_codes_difference` reads them); `None` where a product or the sum
/// passes its carrier. At the full step it is the first coefficient `a` of the section's own parabola `e(μ) = aμ + bμ²`; no
/// reread reads the second since the step fluxes (November 5), so `b` is unread on the section itself. With the next
/// section's covector and the step at the halvings it stood at, it is the step's transfer ([`Receipt::transfer`]).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn predicted_change(field: &Constitution, g: &[i128], step: &[i128], halvings: u32) -> Option<i64> {
    let mut total = 0i128;
    for &(start, len, grain) in &field.families_all() {
        let shift = if grain == MATERIAL_BITS { 40 + grain - 20 } else { 24 + grain - 20 };
        let mut family = 0i128;
        for i in start..start + len {
            family = family.checked_add(g[i].checked_mul(-release(step[i], halvings))?)?;
        }
        total = total.checked_add(family >> shift)?;
    }
    i64::try_from(total).ok()
}

/// [measurement; theory, November 12, G96's third branch] **A step's first-order change by founded part**: [`predicted_change`]'s
/// sum with each family's terms gathered by the part each entry belongs to (`parts`, [`Constitution::founded_parts`]; index [`PARTS`] the
/// old entries, which no part holds), each gathered family sum released onto the codes' `2^(−20)` bits as the total releases it.
/// So the parts sum to the total less the releases' floors, at most one unit a family and part, which a reader keeps as the
/// total's rest. `None` where a product or a sum passes its carrier. A reading: the step is not changed. Why: a section's
/// predicted price is a total over every part, and a reading names its partition beside its total (the guide's rule of November
/// 11); on tp5 that price burst a hundredfold before the card refused a sum, and which part's covector burst is the question
/// G96's rule asks before eight times returns.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn predicted_parts(field: &Constitution, g: &[i128], step: &[i128], halvings: u32, parts: &[u8]) -> Option<[i64; PARTS + 1]> {
    let mut by = [0i128; PARTS + 1];
    for &(start, len, grain) in &field.families_all() {
        let shift = if grain == MATERIAL_BITS { 40 + grain - 20 } else { 24 + grain - 20 };
        let mut family = [0i128; PARTS + 1];
        for i in start..start + len {
            let p = parts.get(i).map_or(PARTS, |&p| if p == OLD_PART { PARTS } else { usize::from(p) });
            family[p] = family[p].checked_add(g[i].checked_mul(-release(step[i], halvings))?)?;
        }
        for (b, f) in by.iter_mut().zip(family) {
            *b = b.checked_add(f >> shift)?;
        }
    }
    let mut out = [0i64; PARTS + 1];
    for (o, b) in out.iter_mut().zip(by) {
        *o = i64::try_from(b).ok()?;
    }
    Some(out)
}

/// What one section's deposit pass returns ([`deposit_pass`]): the step, and the four first-order prices a section's receipt carries
/// ([`Receipt`]: the transfer of the step before, the external price, the step's own and its parts').
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DepositPass {
    pub(crate) step: Vec<i128>,
    pub(crate) transfer: Option<i64>,
    pub(crate) external: Option<i64>,
    pub(crate) predicted: Option<i64>,
    pub(crate) parts: Option<[i64; PARTS + 1]>,
}

/// A chunk's sums of the four prices on their families' grains, each `None` once a product or a sum passed its carrier.
#[derive(Clone, Copy)]
struct PriceSums {
    transfer: Option<i128>,
    external: Option<i128>,
    predicted: Option<i128>,
    parts: Option<[i128; PARTS + 1]>,
}

impl PriceSums {
    fn zero(transfer: bool) -> Self {
        Self { transfer: transfer.then_some(0), external: Some(0), predicted: Some(0), parts: Some([0; PARTS + 1]) }
    }

    fn join(self, o: Self) -> Self {
        let add = |a: Option<i128>, b: Option<i128>| a.zip(b).and_then(|(a, b)| a.checked_add(b));
        let parts = self.parts.zip(o.parts).and_then(|(a, b)| {
            let mut out = [0i128; PARTS + 1];
            for k in 0..=PARTS {
                out[k] = a[k].checked_add(b[k])?;
            }
            Some(out)
        });
        Self { transfer: add(self.transfer, o.transfer), external: add(self.external, o.external), predicted: add(self.predicted, o.predicted), parts }
    }
}

/// `g · (−s)` added to a price's sum, `None` once the product or the sum passes its carrier.
fn price_term(sum: &mut Option<i128>, g: i128, s: i128) {
    *sum = sum.and_then(|a| g.checked_mul(-s).and_then(|p| a.checked_add(p)));
}

/// [realization; the lead, November 20, the engineering report's host deposit (A4 and the phases read)] **A section's deposit in one pass
/// a family**: for each entry, its external step from the moments before (`deposit_step` at its rate), its covector on the step's grain
/// ([`on_step_grain`]), its moments moved ([`toward`], or opened at its first nonzero covector), its step from the moments after (with its
/// carried remainder where the learner carries one), and its terms of the four prices: [`predicted_change`]'s sum for the transfer of the
/// step before (`last`, at its halvings), the external price and the step's own, and [`predicted_parts`]'s by founded part (`parts`).
/// Every entry reads only its own moments, rate, remainder and covector, so the entries are split across the host's cores in chunks; each
/// price's terms meet on their family's grain and are released once a family (`≫ shift`), as [`predicted_change`] releases them, so the
/// chunks' sums give the same bits in any bracketing (integer sums, the guide's precision law). A product or a sum past its 128-bit carrier
/// reads `None` for that price as it did; the only reading that can differ from the serial order's is a `None` at partial sums past
/// `2^127` in one bracketing and not another, where the line's largest price stands near `2^40` (`agent-inferred`). A covector's square
/// past its carrier refuses the section, as it did. Entries no family holds keep the serial law's treatment: moments moved by the raw
/// covector, no step and no price. Why: on the store line at 1,859,961 entries the section's deposit took about 58 ms on the host, eight
/// whole-layout passes four of them serial, while the card stood idle (`STORE_DEPOSIT_PARTS`, the phases read of November 20); every bit
/// of the step, the moments, the remainders and the prices stands as the serial passes formed them (the test
/// `the_deposit_in_one_pass_is_the_serial_passes_bit_for_bit`).
#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn deposit_pass(families: &[(usize, usize, u32)], g: &[i128], first: &mut [i128], second: &mut [i128], rates: &[u32], mut remainder: Option<&mut [i64]>, mut carried: Option<(&mut [i32], &mut [i32])>, last: Option<&HeldStep>, parts: &[u8], budget: Option<(&[u64], BudgetLaw)>) -> Result<DepositPass> {
    // A chunk of entries a core takes at once; seven under test, so the tiny fields' families are cut in many places.
    #[cfg(not(test))]
    const CHUNK: usize = 1 << 13;
    #[cfg(test)]
    const CHUNK: usize = 7;
    let n = first.len().min(second.len()).min(g.len());
    let last = last.filter(|l| l.step.len() >= n);
    let mut step = vec![0i128; n];
    // The families as a partition: sorted by start, disjoint (the serial passes would have grained an entry once a family it lies in).
    // [the formal thread's law of November 29 19:25 UTC] each family's fan-in where the step's budget is its chain's ([`Learner::budget`])
    let shaped: Vec<(usize, usize, u32, u64)> = families.iter().enumerate().map(|(i, &(s, l, g))| (s, l, g, budget.and_then(|(b, _)| b.get(i).copied()).unwrap_or(1))).collect();
    let law = budget.map_or(BudgetLaw::Moments, |(_, l)| l);
    let mut sorted: Vec<(usize, usize, u32, u64)> = shaped.into_iter().filter(|&(start, len, _, _)| len > 0 && start < n).collect();
    sorted.sort_unstable_by_key(|f| f.0);
    if sorted.windows(2).any(|w| w[0].0 + w[0].1 > w[1].0) || sorted.iter().any(|&(start, len, _, _)| start + len > n) {
        return refuse("a deposit over families that overlap or pass the material");
    }
    let refused = || TowerError::Refused("a covector's square outgrew its 128-bit carrier");
    let (mut transfer, mut external, mut predicted) = (last.map(|_| 0i128), Some(0i128), Some(0i128));
    let mut by = Some([0i128; PARTS + 1]);
    let mut at = 0usize;
    for &(start, len, grain, cols) in &sorted {
        // Entries before this family that no family holds: moments moved by the raw covector, no step.
        for k in at..start {
            let square = g[k].checked_mul(g[k]).ok_or_else(refused)?;
            if first[k] == 0 && second[k] == 0 {
                (first[k], second[k]) = (g[k], square);
            } else if let Some((cf, cs)) = carried.as_mut() {
                first[k] = toward_carried(first[k], &mut cf[k], g[k], FIRST_RATE)?;
                second[k] = toward_carried(second[k], &mut cs[k], square, SECOND_RATE)?;
            } else {
                first[k] = toward(first[k], g[k], FIRST_RATE);
                second[k] = toward(second[k], square, SECOND_RATE);
            }
        }
        at = start + len;
        let shift = if grain == MATERIAL_BITS { 40 + grain - 20 } else { 24 + grain - 20 };
        // [definition; the formal thread's law of November 29 19:25 UTC, Brandon's limb lens of 19:03 UTC] **The step's budget is its
        // chain's**: in a material map read as rows of its fan-in, each entry's step is divided by its row's and its column's pooled second
        // moments over the map's, `√(R_i C_j / S)` (taken as `⌊√R_i⌋ ⌊√C_j⌋ / ⌊√S⌋ + 1`, each root inside its word), in place of its own
        // `⌊√v⌋ + 1`: the moments are the entries' own and move as they do, and only the divisor is pooled over the chain the entry
        // stands on (Adafactor's factored moment). Biases and maps of one column keep their own.
        if cols > 1 && grain == MATERIAL_BITS && len % cols as usize == 0 {
            let fam = budget_family(law, start, len, cols as usize, grain, g, &mut first[start..start + len], &mut second[start..start + len], &mut step[start..start + len], rates, remainder.as_deref_mut().map(|r| &mut r[start..start + len]), carried.as_mut().map(|(cf, cs)| (&mut cf[start..start + len], &mut cs[start..start + len])), last, parts)?;
            let close = |total: Option<i128>, family: Option<i128>| total.zip(family).and_then(|(t, f)| t.checked_add(f >> shift));
            transfer = close(transfer, fam.transfer);
            external = close(external, fam.external);
            predicted = close(predicted, fam.predicted);
            by = by.zip(fam.parts).and_then(|(mut b, f)| {
                for k in 0..=PARTS {
                    b[k] = b[k].checked_add(f[k] >> shift)?;
                }
                Some(b)
            });
            continue;
        }
        let chunks = len.div_ceil(CHUNK);
        let rems: Vec<Option<&mut [i64]>> = match remainder.as_deref_mut() {
            Some(r) => r[start..start + len].chunks_mut(CHUNK).map(Some).collect(),
            None => (0..chunks).map(|_| None).collect(),
        };
        // [the lead, November 21, E4 of #1088] The moments' carried remainders, chunked as the moments are.
        let cars: Vec<Option<(&mut [i32], &mut [i32])>> = match carried.as_mut() {
            Some((cf, cs)) => cf[start..start + len].chunks_mut(CHUNK).zip(cs[start..start + len].chunks_mut(CHUNK)).map(Some).collect(),
            None => (0..chunks).map(|_| None).collect(),
        };
        let chunk = |c: usize, m: &mut [i128], v: &mut [i128], s: &mut [i128], mut r: Option<&mut [i64]>, mut car: Option<(&mut [i32], &mut [i32])>| -> Result<PriceSums> {
            let mut sums = PriceSums::zero(last.is_some());
            let mut parts_ok = true;
            for j in 0..m.len() {
                let k = start + c * CHUNK + j;
                let raw = g[k];
                if let Some(l) = last {
                    price_term(&mut sums.transfer, raw, release(l.step[k], l.halvings));
                }
                price_term(&mut sums.external, raw, deposit_step(m[j], v[j], grain, rates[k]));
                let gk = on_step_grain(grain, raw);
                let square = gk.checked_mul(gk).ok_or_else(refused)?;
                if m[j] == 0 && v[j] == 0 {
                    (m[j], v[j]) = (gk, square);
                } else if let Some((cf, cs)) = car.as_mut() {
                    m[j] = toward_carried(m[j], &mut cf[j], gk, FIRST_RATE)?;
                    v[j] = toward_carried(v[j], &mut cs[j], square, SECOND_RATE)?;
                } else {
                    m[j] = toward(m[j], gk, FIRST_RATE);
                    v[j] = toward(v[j], square, SECOND_RATE);
                }
                s[j] = match r.as_deref_mut() {
                    None => deposit_step(m[j], v[j], grain, rates[k]),
                    Some(carried) => {
                        let fine = deposit_step(m[j], v[j], grain + REMAINDER_BITS, rates[k]);
                        let sum = i128::from(carried[j]) + fine;
                        let whole = sum >> REMAINDER_BITS;
                        carried[j] = (sum - (whole << REMAINDER_BITS)) as i64;
                        whole
                    }
                };
                price_term(&mut sums.predicted, raw, s[j]);
                if parts_ok && let Some(p) = sums.parts.as_mut() {
                    let at = parts.get(k).map_or(PARTS, |&p| if p == OLD_PART { PARTS } else { usize::from(p) });
                    match raw.checked_mul(-s[j]).and_then(|x| p[at].checked_add(x)) {
                        Some(x) => p[at] = x,
                        None => parts_ok = false,
                    }
                }
            }
            if !parts_ok {
                sums.parts = None;
            }
            Ok(sums)
        };
        let fam = first[start..start + len]
            .par_chunks_mut(CHUNK)
            .zip(second[start..start + len].par_chunks_mut(CHUNK))
            .zip(step[start..start + len].par_chunks_mut(CHUNK))
            .zip(rems.into_par_iter())
            .zip(cars.into_par_iter())
            .enumerate()
            .map(|(c, ((((m, v), s), r), car))| chunk(c, m, v, s, r, car))
            .try_reduce(|| PriceSums::zero(last.is_some()), |a, b| Ok(a.join(b)))?;
        let close = |total: Option<i128>, family: Option<i128>| total.zip(family).and_then(|(t, f)| t.checked_add(f >> shift));
        transfer = close(transfer, fam.transfer);
        external = close(external, fam.external);
        predicted = close(predicted, fam.predicted);
        by = by.zip(fam.parts).and_then(|(mut b, f)| {
            for k in 0..=PARTS {
                b[k] = b[k].checked_add(f[k] >> shift)?;
            }
            Some(b)
        });
    }
    for k in at..n {
        let square = g[k].checked_mul(g[k]).ok_or_else(refused)?;
        if first[k] == 0 && second[k] == 0 {
            (first[k], second[k]) = (g[k], square);
        } else if let Some((cf, cs)) = carried.as_mut() {
            first[k] = toward_carried(first[k], &mut cf[k], g[k], FIRST_RATE)?;
            second[k] = toward_carried(second[k], &mut cs[k], square, SECOND_RATE)?;
        } else {
            first[k] = toward(first[k], g[k], FIRST_RATE);
            second[k] = toward(second[k], square, SECOND_RATE);
        }
    }
    let narrow = |v: Option<i128>| v.and_then(|v| i64::try_from(v).ok());
    let parts = by.and_then(|b| {
        let mut out = [0i64; PARTS + 1];
        for (o, v) in out.iter_mut().zip(b) {
            *o = i64::try_from(v).ok()?;
        }
        Some(out)
    });
    Ok(DepositPass { step, transfer: narrow(transfer), external: narrow(external), predicted: narrow(predicted), parts })
}

/// The pooled divisors of a map's second moments: each row's `⌊√R_i⌋`, each column's `⌊√C_j⌋` and the map's `⌊√S⌋`.
fn pooled_roots(v: &[i128], cols: usize) -> (Vec<i128>, Vec<i128>, i128) {
    let rows = v.len() / cols;
    let row: Vec<i128> = (0..rows).into_par_iter().map(|i| (v[i * cols..(i + 1) * cols].iter().map(|&x| x.max(0) as u128).sum::<u128>()).isqrt() as i128).collect();
    let col: Vec<u128> = (0..cols).into_par_iter().map(|j| (0..rows).map(|i| v[i * cols + j].max(0) as u128).sum::<u128>()).collect();
    let all: u128 = col.iter().sum();
    (row, col.into_iter().map(|c| c.isqrt() as i128).collect(), all.isqrt() as i128)
}

/// The pooled divisor at row `i`, column `j`: `⌊√R_i⌋ ⌊√C_j⌋ / ⌊√S⌋ + 1`.
fn pooled_root(r: &(Vec<i128>, Vec<i128>, i128), i: usize, j: usize) -> i128 {
    r.0[i] * r.1[j] / r.2.max(1) + 1
}

/// [definition; the lead, November 29 21:50 UTC, on Brandon's limb lens of 19:03 UTC] **Which budget a map's steps share** ([`Learner::budget`]).
/// `Moments`: each entry's divisor is its row's and its column's pooled second moments, the chain's history (`√(R_i C_j / S)` over `v`).
/// `Present`: each entry's divisor is its chain's present coherent activity, the first moments' squares pooled over its row and its column
/// (`√(R'_i C'_j / S')` over `m²`), scaled so the map's whole expected gain `Σ m² / divisor` stands at its own law's `Σ m² / (⌊√v⌋ + 1)`:
/// the map keeps its budget, and the budget goes to the entries whose chain is active now. Why the scale is kept: on W142b's state at
/// section 2,000 the present divisor unscaled stood three to seven times under the entries' own on the fine field's maps (the first
/// moment's square is a small part of the second moment), which is a larger rate and not the lens (`read-budget`).
///
/// `Signed` (the run-time thread's law of November 29 22:24 UTC, on Brandon's remainders with a direction): `divisor² = max(v_ij,
/// R_i C_j / S) = R_i C_j / S + E⁺`, `E = v − R Cᵀ / S` the remainder of the second moment's division by its chain's quotient. Where
/// `E > 0` row `i` and column `j` belong to one law and the entry keeps its own moment, that law's unit; where `E < 0` the entry is a
/// crossing of two laws, what reaches it is cross-talk, and it steps over the chain's unit (`E = Σ_k S_k (r_k − r̄)(c_k − c̄)ᵀ` over the
/// laws sharing the block, zero row and column sums: the ports cannot see it). Taken as `max(⌊√v⌋ + 1, ⌊√R_i⌋ ⌊√C_j⌋ / ⌊√S⌋ + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BudgetLaw {
    Moments,
    Present,
    Signed,
}

/// Each entry's divisor under `law`, for a map's moments `m`, `v` read as rows of `cols`.
fn budget_divisors(law: BudgetLaw, m: &[i128], v: &[i128], cols: usize) -> Vec<i128> {
    match law {
        BudgetLaw::Moments => {
            let r = pooled_roots(v, cols);
            (0..v.len()).map(|j| pooled_root(&r, j / cols, j % cols)).collect()
        }
        BudgetLaw::Signed => {
            let r = pooled_roots(v, cols);
            (0..v.len()).map(|j| deposit_root(v[j]).max(pooled_root(&r, j / cols, j % cols))).collect()
        }
        BudgetLaw::Present => {
            let squares: Vec<i128> = m.iter().map(|&x| x.saturating_mul(x)).collect();
            let r = pooled_roots(&squares, cols);
            let now: Vec<i128> = (0..m.len()).map(|j| pooled_root(&r, j / cols, j % cols)).collect();
            // the map's expected gain under its own divisors and under the present ones, each `Σ m² / divisor` on m's grain
            let m2 = |x: i128| x.saturating_mul(x);
            let own: i128 = m.iter().zip(v).map(|(&x, &w)| m2(x) / deposit_root(w)).sum();
            let present: i128 = m.iter().zip(&now).map(|(&x, &d)| m2(x) / d).sum();
            if own <= 0 || present <= 0 {
                return (0..v.len()).map(|j| deposit_root(v[j])).collect();
            }
            // d · present / own, the two sums shifted down together until the product fits its word
            let top = now.iter().copied().max().unwrap_or(1).max(1);
            let bits = |x: i128| 128 - x.leading_zeros() as i32;
            let shift = (bits(present) + bits(top) - 120).max(0) as u32;
            let (p, o) = (present >> shift, (own >> shift).max(1));
            now.iter().map(|&d| (d * p / o).max(1)).collect()
        }
    }
}

/// [realization; the formal thread's law of November 29 19:25 UTC] **A material map's deposit under its chain's budget** ([`deposit_pass`],
/// [`Learner::budget`]): the external step from the moments before, read through their pooled divisor; the moments moved as every entry's
/// are; the step from the moments after, through theirs; the same prices, remainders and carried moments as the entry's own law. Integer
/// sums, so the bits are the same on any partition of the map.
#[allow(clippy::too_many_arguments)]
fn budget_family(law: BudgetLaw, start: usize, len: usize, cols: usize, grain: u32, g: &[i128], m: &mut [i128], v: &mut [i128], s: &mut [i128], rates: &[u32], mut remainder: Option<&mut [i64]>, mut carried: Option<(&mut [i32], &mut [i32])>, last: Option<&HeldStep>, parts: &[u8]) -> Result<PriceSums> {
    let refused = || TowerError::Refused("a covector's square outgrew its 128-bit carrier");
    let mut sums = PriceSums::zero(last.is_some());
    let before = budget_divisors(law, m, v, cols);
    for j in 0..len {
        let k = start + j;
        let raw = g[k];
        if let Some(l) = last {
            price_term(&mut sums.transfer, raw, release(l.step[k], l.halvings));
        }
        price_term(&mut sums.external, raw, deposit_over(m[j], before[j], grain, rates[k]));
        let gk = on_step_grain(grain, raw);
        let square = gk.checked_mul(gk).ok_or_else(refused)?;
        if m[j] == 0 && v[j] == 0 {
            (m[j], v[j]) = (gk, square);
        } else if let Some((cf, cs)) = carried.as_mut() {
            m[j] = toward_carried(m[j], &mut cf[j], gk, FIRST_RATE)?;
            v[j] = toward_carried(v[j], &mut cs[j], square, SECOND_RATE)?;
        } else {
            m[j] = toward(m[j], gk, FIRST_RATE);
            v[j] = toward(v[j], square, SECOND_RATE);
        }
    }
    let after = budget_divisors(law, m, v, cols);
    let mut parts_ok = true;
    for j in 0..len {
        let k = start + j;
        let root = after[j];
        s[j] = match remainder.as_deref_mut() {
            None => deposit_over(m[j], root, grain, rates[k]),
            Some(carried) => {
                let fine = deposit_over(m[j], root, grain + REMAINDER_BITS, rates[k]);
                let sum = i128::from(carried[j]) + fine;
                let whole = sum >> REMAINDER_BITS;
                carried[j] = (sum - (whole << REMAINDER_BITS)) as i64;
                whole
            }
        };
        let raw = g[k];
        price_term(&mut sums.predicted, raw, s[j]);
        if parts_ok && let Some(p) = sums.parts.as_mut() {
            let at = parts.get(k).map_or(PARTS, |&p| if p == OLD_PART { PARTS } else { usize::from(p) });
            match raw.checked_mul(-s[j]).and_then(|x| p[at].checked_add(x)) {
                Some(x) => p[at] = x,
                None => parts_ok = false,
            }
        }
    }
    if !parts_ok {
        sums.parts = None;
    }
    Ok(sums)
}

/// [definition; agent-inferred, November 1] **The field's learner**: the field, the covector's two
/// moments and the step's rate `2^(−k)`. The deposit is the tower's ([`super::TowerLearner`]),
/// with one difference: a coordinate's moments open at its own first nonzero covector (`m = g`,
/// `v = g²`), not at the section the learner first read. The returns and the readout open at zero,
/// so the charts' covectors first arrive sections later; moments opened from zero would step them
/// two to four times the declared rate until the second moment caught up (the review of
/// November 1).
///
/// **The step deposits at its size** (Brandon, November 5: the step fluxes): `m/(⌊√v⌋ + 1)` at
/// `2^(−rate)`, at most about 4.2 times its rate by Cauchy–Schwarz over the moments' rates
/// (agent-inferred), and no reread decides it. What it does is priced as the learner passes:
/// predicted on its own section, transferred onto the next section's covector, and external before
/// the covector moves the moments ([`Receipt`]); the moments carry every covector, a
/// contraction's and an expansion's alike.
///
/// History, kept as history. *November 1*: **a step was held and read on the next regions** (the
/// tower's acceptance 77, [`super::TowerLearner::next_section`]): a step certified on its own
/// section was held, and the next section's regions were read under the material before it and its
/// size read on them by the one bounded law of a step's size ([`scaled`]): it stood at its size, at
/// half, or at the parabola's halving where it coded them no higher, or was refused (the material
/// before it stood). The moments stayed as they moved. Why (the first reading on the card,
/// November 1): the certificate read only its own section, and the held-out answer code rose at the
/// second lap and the third (5.38, 5.49, 6.18 bits a class) while the passage's own code fell every
/// section; the tower had recorded this failure and its repair, and the field had been built without
/// it. *November 3*: the held read was set aside ([`Learner::read_held`], `false`, with its
/// reason there) and stands since as a declared comparison only. *November 5*: the certificate
/// itself was retired, because it kept a step only where its own section reread lower, a selection
/// on the code that discarded what an expansion measures ([`Learner::section_realized`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Learner {
    pub field: Constitution,
    pub(crate) first: Vec<i128>,
    pub(crate) second: Vec<i128>,
    pub rate_bits: u32,
    /// The founding key bytes read so far: the founding's, then each growth's.
    pub drawn: usize,
    /// The laps the learner has read (an exterior walk's count, so a continued run keeps its
    /// keyed masks and order moving rather than replaying the first lap's).
    pub laps: u64,
    pub(crate) held: Option<HeldStep>,
    /// [definition; agent-inferred, November 3, §16.30] Whether a deposited step is held and read on the next regions
    /// before it stands (the tower's acceptance 77). The field's law is `false`: a step stands at its size (certified
    /// on its own section, strictly fewer bits there, [`scaled`], until November 5; since then the step fluxes), and the
    /// next regions are read under it as they come. The reason below is the November 3 reading, when the certificate
    /// still stood.
    /// Why: from the same trained state, two laps read the held answers' joint code at 3.200 and 3.160 bits a byte with
    /// the steps standing unread against 3.204 and 3.174 with the next-section read, in 171 s a lap against 280 s (the
    /// read refused 30% of the steps and halved 55%: a step that lowers its own section's code raises another
    /// section's about as often as gradient noise says, so the read mostly threw away and shrank good steps). `true`
    /// keeps the read as a declared comparison. Not carried in the learner's text.
    pub read_held: bool,
    /// [definition; theory, November 10 19:05] The founded parts' deposit rates ([`RateParts`]), carried in the learner's text; none
    /// (every entry at `rate_bits`) in a state without them.
    pub rate_parts: Option<RateParts>,
    /// [definition; theory, November 12 00:20, the Einstein record's U2] **Each entry's own deposit rate**, in bits (the entry steps at
    /// `2^(−rate)`), set between laps by the host law (`tools/part_rates.py blocks`: every block of the material a part of its own, its
    /// rate following its polarization, under the base word where that stands under the floor's) and carried in the learner's text as a
    /// trailing `rates` line, one count an entry. Where it stands it is every entry's rate ([`Learner::entry_rates`]); the parts'
    /// line is kept beside it for its contacts count. None in a state without the line, and after every growth (the law sets it again) but the
    /// triads' ([`Learner::with_triads`]), which keeps each old entry's own rate and opens the triads' entries at the base rate.
    pub own_rates: Option<Vec<u32>>,
    /// [definition; the lead, November 17, the step back's record §11] **The store's leak**, in bits: after a section's step every material
    /// entry relaxes toward rest by `2^(−leak)` of itself, `θ ← θ − release(θ, leak)` (to the nearest grain, a half away from zero, so an
    /// entry under `2^(leak − 1)` grains stands where it is). An entry held by its own rate (past [`HELD_RATE`] bits) is outside the
    /// deposit and does not leak. Why: no store is at rest (CLAUDE.md, November 11): a store holds by upkeep and relaxes through its one
    /// coupling, and the deposit had none, so an entry moved once stood for ever and a structure the passage keeps driving had no advantage
    /// over what one section left behind. With the leak an entry's steady state is `2^(leak − rate)` times the mean of its own step's
    /// ratio `m / (⌊√v⌋ + 1)`: what its flux keeps up. Carried in the learner's text as a trailing `leak K` line after the rates' and only
    /// where set, so every state without one reads and writes byte for byte as before; none on a state without the line. Kept by every
    /// growth. Its value is a trial's bracket until a law gives it (`agent-inferred`, November 17: the deposit's own rate was the first
    /// candidate, the balance of a store's noise against its dissipation). Read on November 22 (`agent-inferred`; that day's record on a
    /// release, §3.3 and §5.4): a part the code reads as a ratio to its own power rests under the leak at a root mean square of
    /// `2^(−rate) √(c 2^(leak − 1))`, `c` its growth of power an entry a section over `2^(−2 rate)`, and turns there by the leak alone.
    /// So at the rate itself such a part shrinks to a sixteenth of the store line's sizes and turns fifteen times as far a section;
    /// the leak that keeps a part where it stands is `1 + 2 log₂(rms · 2^rate) − log₂ c` bits, 16 to 23 by block on the floor line of
    /// November 11, and one value rests no two parts alike.
    pub leak: Option<u32>,
    /// [definition; the formal thread's law of November 29 19:25 UTC, Brandon's limb lens of 19:03 UTC] **The step's budget is its
    /// chain's**: where set, each material map's entry steps over its row's and its column's pooled second moments, `√(R_i C_j / S)`, in
    /// place of its own (`budget_family`), so a law active along a chain is not averaged down by every other law that has touched the
    /// same entries. Carried in the learner's text as a trailing `budget` line after the leak's, only where set. Why: her deposit divided
    /// each entry's step by the root of everything that had touched it; one law pushing the same way survives that, and prose's thousands
    /// of small laws, sharing entries, are averaged down (the composition review of November 29, 0.5).
    pub budget: Option<BudgetLaw>,
    /// [definition; the lead, November 18, the audit of that day §1.8; the precision law (a term is released only by partition, its
    /// remainder accounted)] **The step's carried remainder**, one an entry, on [`REMAINDER_BITS`] bits under the entry's own grain. Where
    /// it is carried, a section's step is formed at that finer grain, `((m ≪ (grain + REMAINDER_BITS)) ≫ rate) / (⌊√v⌋ + 1)`, added to the
    /// entry's remainder, and released to the entry's grain by its whole part (the floor), the rest staying in the remainder for the next
    /// section. Without it the step is the truncated quotient, so an entry whose ratio `m / (⌊√v⌋ + 1)` times `2^(grain − rate)` stands
    /// under one takes no step at all: on the line 38 to 47% of the encodings' entries a section at rate 12, and every one of them at a
    /// rate of 16, which is what bars a cooler deposit from being read. Carried in the learner's text as a trailing `remainder` line after
    /// the leak's and only where present; a state without the line has the truncating step.
    pub remainder: Option<Vec<i64>>,
    /// [definition; the lead, November 21, E4 of #1088 (the precision record §4.4; Lean `HNN/LatticeDeposit`, `release_tracks`)] **The moments'
    /// carried remainders**, one a moment an entry, each on the grain `2^(−rate)` of its moment's own grain. Where carried, a moment moves
    /// toward its input as `t = (g − m) + r`, `m ← m + release(t, rate)`, `r ← t − release(t, rate) 2^rate`: what a section's move drops under
    /// the moment's grain waits in `r` and moves the moment when it carries, so the moment stays within a grain of its true mean at any size.
    /// Without them a move that releases to zero is forced to one grain toward its input ([`toward`]), a step that stands where a carried
    /// remainder belongs. Carried in the learner's text as two trailing lines (`carried_first`, `carried_second`) after the remainder's,
    /// and only where present; a state without them has the forced grain.
    pub carried: Option<(Vec<i32>, Vec<i32>)>,
    /// [definition; the lead, November 21, E5 of #1088 (the October lattice deposit; Lean `HNN/LatticeDeposit`, `lattice_deposit_accounting`;
    /// atlas `hnn.lattice-deposit`)] **The forward reads each family's read part, and the deposit integrates under it**: each entry is its
    /// read part on its family's lattice plus a carried rest under half of that lattice's unit, and the material every forward and every
    /// reader reads is the read part. A section's step adds to the read part and its rest, and the read part moves only where their sum
    /// crosses a lattice point, so `read + rest + Σ released = start + Σ steps`.
    /// [definition; the lead, November 22, the second precision pass (the record of November 21, "a grain is a relation between grains",
    /// §4 and §7; atlas `radix.grain-is-a-relation`)] **A family's lattice is a relation to its own spread**: its unit is the power of two one
    /// place under its whole words' standing spread (the rms of a save's end less the mean of the states since the save before), read from
    /// the machine at a save and carried in this line, never a tolerance handed in by number ([`Lattice`]). Carried in the learner's text as
    /// two trailing lines (`lattice`, `lattice_rest`) after the moments' carried lines, and only where present.
    /// [definition; the run-time thread, November 30] Where the lattice holds a window ([`LatticeWindow`]) the states its spread is read
    /// over are counted here and the lattice is re-founded when the count closes ([`Learner::lattice_tick`]), a third trailing line
    /// (`lattice_window`); without one the trainer re-founds at its saves.
    pub lattice: Option<Lattice>,
    /// [measurement; §16.41] The step the last section stood at, the operand of the next section's
    /// [`Receipt::transfer`]; a reading's operand, not carried in the learner's text, cleared by every growth, and not
    /// kept under the held read (whose next section moves the step before pricing it).
    pub(crate) last: Option<HeldStep>,
    /// [definition; theory, November 12 (the record of the opening's room, §4 item 5)] **The pass's place** over a store of documents
    /// ([`StorePass`]), carried as the learner's text's last line and only where present, so every state of the code line reads and
    /// writes byte for byte as before; none on a learner that has not crossed to a store. Kept by every growth.
    pub pass: Option<StorePass>,
}

/// [definition; theory, November 12 (the record of the opening's room, §4 items 1, 3 and 5)] **A pass's place over a store of
/// documents**: the store's role read (its prefix, its training store) and the SHA-256 of its `STORE.tsv`, the stretches taken, the law
/// of a stretch's two draws (contexts and runs each on an octave uniform over `least·[2^0, 2^1)` to `least·[2^(octaves−1), 2^octaves)`),
/// the section's two declared bounds (its regions' pairs of sites and its sites), and each slice's place, in the store's order: its piece,
/// its cursor in the piece and the places taken from it. The cut itself (the trainer's, `train-store`) reads only this line and the store.
/// Why in the learner's state (the record §4 items 3 and 5): a section is the unit a deposit consumes, so its extent is law and is carried
/// in the state, never read from the device or a run's argument; the pass's place is what a continued run reads on from.
///
/// [definition; agent-inferred, November 15, the record of the states a field trains on, §3 and §5] `own`: **the states are the field's
/// own**, each stretch's one state the release's own at a crossing of its octaves ([`crate::passage::own_state_of`]) in place of a keyed
/// draw ([`crate::passage::state_of`]). Written as the word `own` after the bounds and only where set, so every state of the line reads and
/// writes byte for byte as before. Why in the state: which states a field trains on is law (it sets the temperature the field holds, the
/// record §1), and a law is carried in the learner's state, never in a run's switch (CLAUDE.md, November 8).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StorePass {
    pub role: String,
    pub store: String,
    pub stretches: u64,
    pub least: u64,
    pub octaves: u64,
    pub pairs: u64,
    pub sites: u64,
    pub own: bool,
    pub slices: Vec<PassSlice>,
    /// [definition; agent-inferred, November 16, the theory thread's Build B of 18:58 UTC] The world that answers the field's act, where one
    /// is joined ([`PassWorld`]).
    pub world: Option<PassWorld>,
    /// [definition; agent-inferred, the lead, November 18, the audit of that day §1.4 and the night's text run] **The frontier's share**: of
    /// every eight stretches, keyed by the stretch's count, this many are read at the frontier ([`crate::passage::frontier_cut_of`],
    /// [`crate::passage::frontier_state_of`]): the context known and the next place alone open, the region ending there, which is the
    /// state a writer in place order meets at every place it writes. Zero where the pass has none. Written as the line's last two words,
    /// `frontier E`, and only where set, so every state of the line reads and writes byte for byte as before. Why in the state: which
    /// states a field trains on is law (CLAUDE.md, November 8). Why the share: from lap 1 to lap 94 the line compared a place at the
    /// writer's frontier only among a writer state's open places, about 92% of which lie past it (the audit's count from the law, §1.4);
    /// fifteen passes compared there alone took the panel written one place a read from 38% to 76% of its words in the lexicon (the
    /// level's design record of November 17, §12).
    pub frontier: u64,
    /// [definition; the lead, November 18, the frontier record §6; `agent-inferred`] **The frontier's stretches are read as known streams**
    /// ([`crate::field::Region::before`]): each known place of a stretch at the frontier hears only what stands before it, which is the row a
    /// passage read by two streams gives its open place ([`crate::field::Constitution::strand_pass`]), so a state trained on it stands in
    /// the regime that read is in. Written as the word `before` after the frontier's share (`frontier E before`), only where set; a pass
    /// with no frontier share has none.
    pub before: bool,
    /// [definition; the lead, November 18, the frontier record §6; `agent-inferred`] **The frontier's stretches are read by two streams**
    /// ([`crate::field::Region::strand`]): the stretch is its known stream and an open place at every place, so every place of it is
    /// compared at its own frontier in one forward, where a stretch read at the frontier compares its last place alone. Written as the
    /// word `strand` after the frontier's share (`frontier E strand`), only where set, and never beside `before`.
    pub strand: bool,
    /// [the lead, November 18] **Their odd strand contacts face the past** ([`crate::field::Region::past`]): the word `past` after
    /// `before` or `strand` (`frontier E strand past`), only where set.
    pub past: bool,
    /// [the lead, November 18, the record of the two streams §15] **Their row of the site after reads the second site before**
    /// ([`crate::field::Region::second`]): the word `second` last, after `before` or `strand` and after `past` where that stands
    /// (`frontier E strand past second`), only where set.
    pub second: bool,
    /// [definition; the lead, November 21, Brandon's 04:54Z] The terrain whose own records the pass meets beside its slices, held by its
    /// tension ([`PassTerrain`]); written as its own line after the pass line, only where set.
    pub terrain: Option<PassTerrain>,
    /// [definition; the lead, November 24, Brandon's 21:57Z ("ultimately I'd prefer simultaneous"); `agent-inferred`, a guess at the law
    /// fixed before its arm] **The slices held by their tension**: each slice's field code at its open places in the last section that read
    /// it (millionths of a bit a place, the opening's code the section's receipt reads), in the store's order. Where set, the cut takes the
    /// slice whose own clock stands furthest behind ([`StorePass::slice_clock`], [`crate::passage::Cut::next`]), so a slice is read at its octets' share weighed by how
    /// much news it still holds for the field: the terrain's law of November 21 ([`PassTerrain`]), read between the passage's slices. Every
    /// piece is still read once a pass and in order; only the interleave moves. A slice with no reading yet weighs as the mean of those
    /// with one (as its quota alone where none has). Written as its own line `tension T₀ … T_(k−1)` after the pass's (and its terrain's),
    /// only where set.
    pub slice_tension: Option<Vec<u64>>,
    /// [definition; the lead, November 25, W113s's reading and Brandon's 03:03Z] **Each slice's own clock under its tension**:
    /// `c_s = Σ places / p_s` over the stretches it gave since its tension was set, `p_s = quota_s T_s / Σ_r quota_r T_r` its share of her
    /// news when it was read ([`crate::passage::clock_step`]), so the clock counts the passage's own places and a slice is due again a gap of
    /// `1/p_s` of them after its last read. Where the tensions are set the cut takes the slice whose clock stands furthest behind
    /// ([`crate::passage::Cut::next`]), so a change of tension moves the rate a slice is read at from then on and carries no debt from
    /// before it. Why: the first form compared `taken_s / (quota_s · T_s)` over the whole pass, so a slice read at its quota for most of a
    /// pass and then given a low tension owed every place read before it: on W113s (from W112's state, 108 million places into its pass) her
    /// conversations and her tool turns, at the two lowest tensions, were read in its first section and in none of the 2,999 after it,
    /// against 2,253 and 94,646 regions on its control. Written as a line `clock C₀ … C_(k−1)` after the tension line, only where the
    /// tensions are set; a tension line with no clock line reads every clock at zero.
    pub slice_clock: Option<Vec<u128>>,
    /// [definition; the lead, November 25, Gemini Neon's audit relayed by Brandon (a coprime-stride walk); W113s's reading] **Each slice's
    /// pieces walked on a golden stride**: where set, slice `s`'s pieces from `W_s` on (the count it had finished when the walk was set) are
    /// read in the order `W_s + (k g) mod M`, `M` the pieces left and `g` the stride nearest `M (√5 − 1)/2` coprime to `M`
    /// ([`crate::passage::golden_stride`]), so every piece is still read once a pass and the slice's stretches are spread over the whole
    /// slice instead of walked down its order. Why: a slice is stored in its documents' order, and a slice read faster in order moves her
    /// toward the stretch she is in: on W113s wikidata, read at nearly three times its control's regions, coded its held stretches 0.048
    /// nats a place dearer. Written as a line `walk W₀ … W_(k−1)` after the clock line (or the tension line, or the pass's), only where set.
    pub slice_walk: Option<Vec<u64>>,
    /// [definition; the lead, November 25, Brandon's 05:32Z and 06:14Z: power at her ports, foveated, read by a flock] **Each slice's trail
    /// and its looks**: `(trail, looks)` a slice, the trail a store of the out-of-sample work a deposit did on the slice's stretches (millionths
    /// of a bit a place, `STORE_TRANSFER`), charged at each reading by `(x − trail)/R` with `R` the readings in a mean's window (its fade,
    /// the line's own clock), and the looks the stretches the slice has given since the trail was set. Where set, the cut takes the slice
    /// with fewest looks for its quota times its trail's weight ([`crate::passage::Cut::trail_weights`]: the trail held between the strongest
    /// and that over twice the count of slices), every look at the pass's octaves: the fovea looked at often, the periphery rarely and never
    /// in a shorter look (W115t: looks shortened to the least octave cost their slices 0.03 to 0.05 nats a place).
    /// Written as a line `trail T₀ … T_(k−1) looks L₀ … L_(k−1)` after the walk line, only where set.
    pub slice_trail: Option<(Vec<i64>, Vec<u64>)>,
    /// [definition; the lead, November 25, Fable's construction (the cut ruler's record of that day)] **The pass reads a slice's
    /// consecutive stretches as one passage**: a section's stretches of one slice that follow each other in its text (none ending its
    /// piece before the next begins) are read as one region up to the field's reach, each stretch's first place a cut at the joined
    /// mask (`Region::stretches`). Written as a line `joined` after the trail's, only where set.
    pub joined: bool,
    /// [definition; the lead, November 26, the formal thread's lever after the class hairs (the cut record's §8.3 and §11)] **A joined
    /// passage heard whole**: with [`StorePass::joined`], its stretches are one region with no cut between them, so every open place hears
    /// every definite site of the stretches before its own, sharply, by the law; the same bound on its length and its pairs. Written as
    /// the line `joined whole` in place of `joined`, only where set.
    pub joined_whole: bool,
}

/// The key that parts a drawn region's count from the passage's draws at the same count (`count`'s octets, [`PassTerrain::region_records`]).
const TERRAIN_COUNT_KEY: u64 = 0x636F_756E_7400_0000;
/// The key of a drawn region's kind (`kind`'s octets, [`PassTerrain::region_kind`]).
const TERRAIN_KIND_KEY: u64 = 0x6B69_6E64_0000_0000;

/// [definition; the lead, November 21; `agent-inferred` (a guess at the law, fixed before its arm): Brandon, 04:52Z and 04:54Z, "do not
/// expect arithmetic or code success without tension reinforcement"; the deterministic panel's openings stood at 4 to 5 of 168 at L17,
/// L71 and L75] **A terrain held by its tension.** A world writes its own records, each `EXPRESSION = ANSWER` on one line
/// (`athena::world::record`), `records` of one kind a region, every answer and its line feed open and every expression known: the condition
/// under which the plain engine founded sums on November 17 (about 160 to 200 thousand records of the law, in any arrangement tried). The
/// share of a section's sites the terrain takes is its tension against the passage's, `T_w / (T_w + T_p)`, where `T_w` is the field's code
/// at the terrain's open places in the last section and `T_p` its code at the passage's open places there (millionths of a bit a place,
/// the opening's code the section's receipt reads): the pass stays on the world while the field's misses on its answers stand above its
/// misses on the passage, and leaves as they are absorbed, never to nothing. Why the share and not a count by hand: on the old line the
/// sums were about a hundredth of a section's places and stood at 2.33 nats over 1.6 million records; met alone or a quarter of a section
/// they were founded inside 200 thousand. `met` counts the records written, the key of the next draw. Written `terrain RECORDS MET T_W
/// T_P` after the pass line, only where set; a terrain with no reading yet (`T_w + T_p = 0`) takes half.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PassTerrain {
    pub records: u64,
    pub met: u64,
    pub tension_world: u64,
    pub tension_passage: u64,
    /// [definition; the lead, November 21, W77's read at section 2000; `agent-inferred`] **The writer's state**: each region's records but its
    /// last stand known whole, and the last record's answer is open from a keyed place to its line feed, where the region ends: the state a
    /// write in place order meets at that place (every earlier place known, nothing to its right). Where unset, every record's answer is
    /// open at once with the next record known to its right. Why: at W77's section 2000 (1.36 million records met, every answer open at
    /// once) the held panel's writes took the arithmetic answers' form and no value, and wrote no bracket, copy or reversal in the world's
    /// form, while the November 17 dwell that founded sums compared a keyed part of a record's answer with the region ending there. Written
    /// as the word `suffix` after the four counts, only where set.
    pub suffix: bool,
    /// [definition; the lead, November 21, the dwells of that morning] **Read by two streams**: each region is read as the pass reads its
    /// frontier where the pass's word is `strand` ([`crate::region::OwnedRegion::strand`], with the pass's `past` and `second`), every place
    /// compared at its own frontier, the expressions' places with the answers'. Why: a dwell on sums from L76's end founded the held digit
    /// in two-sided regions (0.0005 nats) and wrote 0 of 95 held sums free, and the same dwell read by two streams wrote 67 of 96: the
    /// writer writes in the pass's regime, and a law founded in another regime does not reach it. The terrain's tension is then read over
    /// every place of its regions, the expressions' irreducible news included (`agent-inferred`: its share falls only as far as the
    /// answers' news does). Written as the word `strand` after the four counts, only where set, never beside `suffix`.
    pub strand: bool,
    /// [definition; the lead, November 29, Brandon's direction of 19:15 UTC] **The sentence world beside the arithmetic one**: the regions'
    /// kinds turn over the arithmetic world's six and then the sentence world's four (`athena::sentences`), a regular language of sentences
    /// whose grammar recurs and whose answers are fixed by agreement, so every kind is met alike. Written as the word `sentences` last, only
    /// where set. Why: composition carried where one law recurs over short chains of units (67 of 96 held records whole at W136k) and no
    /// prose sentence held; a sentence world one level up gives words the slots their neighbours fill.
    pub sentences: bool,
    /// [definition; the lead, November 30, the subject form's premise] **The sentence world written as plain sentences**: where set (beside
    /// `sentences`), a sentence record is its expression, a space, its answer and a full stop (`the dogs near a red woman run.`), and under
    /// `strand` every place of it is compared, its subject's places with its answer's. Written as the word `plain` after `sentences`, only
    /// where set. Why: answers-only regions left the subjects' places with no comparison, and from section 200 to 600 her own code there
    /// rose about 0.4 bits a place while the bank's join cost them 0.035; and the equals sign's own place coded at 9.9 bits, a frame unlike
    /// her prose, where every place compared at once cost her cut rows +0.037 nats a place (the record of November 28 §22).
    pub plain: bool,
    /// [definition; the run-time thread's law of November 30 02:36 UTC] **One tension a world**: where set (beside `sentences`), the
    /// sentence world's tension `T_s` and its own count of records met; `tension_world` is then the arithmetic world's alone, and each
    /// world takes `sites · T_k / (T_p + T_a + T_s)` of a section, its regions drawn in its own turn of kinds, so a world's misses raise its
    /// own share (as the slices' tensions have since November 24). Written as `worlds T_S MET_S` last, only where set. Why: one budget and
    /// one tension over both worlds left arithmetic 0.355 of the terrain's sites (a sentence region is 97.6 sites, an arithmetic one 35.8),
    /// 0.37 of the line's arithmetic records a section for 1,400 sections, and its panel fell from 64 to 69 of 96 whole to 49 to 53.
    pub worlds: Option<(u64, u64)>,
    /// [definition; the run-time thread's law of November 30 05:07 UTC] **A region's count of records drawn**: where set, a region holds
    /// a count of records drawn at its first record's key as a stretch's context is drawn ([`crate::passage::lengths_of`]): on an octave
    /// uniform over `[1, 2)` to `[RECORDS/2, RECORDS)` and uniform within it, so `RECORDS` (a power of two, two or more) bounds a region's
    /// count from above ([`PassTerrain::region_records`]), and a region's kind is drawn at that key too, since the count of records met
    /// no longer counts regions. Written as the word `drawn` last, only where set. Why: from November 21 18:19 UTC the line's regions
    /// held two records, so a compared answer never had more than one line feed behind it, and a record's far item was addressed
    /// through that line feed: the terrain panel, which set a held record fourth in its region, wrote 53 of 96 whole at a state whose
    /// held records, set second or first, were written 89 and 91 of 96 whole by the same writer, and 8 of its 11 missed copies and
    /// reversals wrote an earlier record's item at the same place of its record. A chain's law reaches the count of units its regions
    /// pose; a count drawn over octaves leaves the nearest record as the one address every region shares.
    pub drawn: bool,
    /// [definition; the run-time thread's law of November 30 05:27 UTC, its schedule rebuilt at 06:50 UTC; `agent-inferred`, a guess at
    /// the law fixed before its arm] **One tension a kind** ([`TerrainKinds`]): where set, each of the terrain's kinds holds its own
    /// tension, a store charged over its own readings ([`TerrainKinds::charge`]); a world's tension (`tension_world`, and `worlds`' where
    /// the terrain holds one a world) is the mean of its kinds', so the terrain's share of a section stands by the law it had. Inside
    /// that share each kind is granted sites by its share of its worlds' tension ([`TerrainKinds::grant`]) and a region is taken where
    /// its kind is owed its sites, the kind owed the most first; what a kind is owed under its next region is carried, so a share under
    /// one region is met when its grants reach one. A section's first grant brings the kind whose turn it is to its region
    /// ([`TerrainKinds::turn_kind`]), one kind a section in order, so every kind is read once in as many sections as there are kinds.
    /// Written `kinds C₀ … C_(K−1) over N₀ … N_(K−1) owed O₀ … O_(K−1) turn R` after `worlds`, only where set (a kind's code, the places
    /// it stands on, the sites it is owed). Why: one tension a world gave every kind of a world
    /// the same regions whatever it missed (at AB9w's section 400 her strands read a seen sum's answer whole in 0.961 of its records
    /// and a seen copy's in 0.999, each kind met in one region of ten), and a kind is the unit a world's law is taken in. What the
    /// tension does not see: a kind whose records repeat (the products' 1,000 expressions) reads cheap on the records it trains and
    /// says nothing of its held ones; a kind's tension is its news only where its records do not repeat.
    pub kinds: Option<TerrainKinds>,
    /// [definition; the run-time thread's law of November 30 05:27 UTC; `agent-inferred`] **The tensions read where the law is compared**:
    /// where set (beside `kinds`), a kind's tension is the comparison's own code at the places its world's law fixes (its answers and
    /// their line feeds, [`crate::realization::Receipt::final_places`]) and the passage's the comparison's own code at its compared places
    /// ([`crate::realization::Receipt::finals`]), in place of the opening's code over every compared place. Written as the word `answers`
    /// after `kinds`, only where set, and refused without `kinds`: read there a learned world's share falls under a region, and without
    /// the sites the kinds are owed a region that does not fit is never met again. Why: the opening's face does not hold a law that
    /// lives in the later ticks (in ABd's section 400 it coded the sentence world's answers at 1.40 bits a place where the comparison's
    /// face coded them at 0.04), and under two streams an arithmetic region's code is 99.8% its operands' draws, which no reader absorbs:
    /// from November 21 to 29 the terrain's tension stood at 1.32 to 1.45 bits a place and it held 25 to 31% of every section's sites
    /// whatever its answers cost. A tension is the news a reader can still absorb, read at the face the law is compared at.
    pub answers: bool,
    /// [definition; the lead, November 30, the run-time thread's world of 06:10 UTC] **The cross world in place of the arithmetic one's
    /// records** (`athena::world::cross_record`): where set, the arithmetic world's regions hold sums and differences as before, products
    /// of a first operand of one to five digits by one digit, and closes, copies and reversals each over one of four sets of symbols (the
    /// digits, the lowercase letters, the capitals, the opening brackets), every set under every move's word; a first operand of four
    /// digits, the lowercase set and a reversal on the capitals are never written (`athena::world::cross_hold`). Written as the word
    /// `cross` last, only where set. Why: at T7's states a copy or a reversal posed on symbols the world never moved wrote a digit at the
    /// move's place in 64 of 64 rows, and at T5's the held products of two digits by one were written whole in 0.480 of their records
    /// against 0.961 for sums: the moves were keyed by the symbols they had moved and the products recited, and a law is a move only
    /// where it stands over symbols and lengths that its records vary.
    pub cross: bool,
    /// [definition; the lead, November 30, the coordinator's ask of 12:36 UTC] **Wide products in place of the arithmetic world's**
    /// (`athena::world::wide_record`): where set (never beside `cross`, which holds them), the arithmetic world's products are a first
    /// operand of one to five digits by one digit, a first operand of four digits never written, and every other kind is the world's own.
    /// Written as the word `wide` last, only where set. Why: at T5's states the held products of two digits by one were written whole in
    /// 0.480 of their records against 0.961 for sums, on 1,000 expressions that repeat: a product's law is read where its operand's length
    /// varies, one width held out.
    pub wide: bool,
    /// [definition; the lead, November 30, the run-time thread's read of 13:49 UTC] **The cross world with its held pair shown**
    /// (`athena::world::cross_record_shown`): where set (only beside `cross`), the reversal on the capitals is written, so every move
    /// stands over the digits, the capitals and the brackets and the lowercase letters stay held under every move. Written as the word
    /// `shown` after `cross`, only where set. Why: a lock pays in full any part of a key its probe lacks, and at K's state the reversal's
    /// address read the capitals at 0.010 where the copy's, shown on them, read 0.913; a move shown on two sets of many symbols is read on
    /// a third it was never shown on.
    pub shown: bool,
    /// [definition; the lead, November 30, GUESS_P3's miss] **Products in every arithmetic region** (`athena::world::product_record`):
    /// where set (never beside `cross` or `wide`), every region of the arithmetic world holds the wide products' records whatever its
    /// kind. Written as the word `products` last, only where set. Why: at WC's section 2,000 the products by 2 to 9 past two digits
    /// write the length and the two end places and miss the interior at chance while the single-digit table stands at 16 of 24, read in
    /// a fifth of the regions a kind; products alone read whether the interior waits on the table or on the carry's composition.
    pub products: bool,
    /// [definition; the lead, November 30, the run-time thread's form of 17:08 UTC] **The cross world with mixed lines**
    /// (`athena::world::cross_record_mixed`): where set (only beside `cross`), half the copies and reversals are mixed lines, each item a
    /// mark of punctuation no move writes with probability one half and otherwise a symbol of the digits, capitals or brackets. Written as
    /// the word `mixed` after `cross` (and `shown`), only where set. Why: the second face's split is deposited only where her face and the
    /// head's shares differ on the written symbol, and on the shown world they tie at every answer (the run-time thread's read of DHE).
    pub mixed: bool,
    /// [definition; the lead, November 30, the run-time thread's ask of 17:33 UTC] **Mixed lines of the shown symbols alone**
    /// (`athena::world::cross_record_mixed_unmarked`): where set (only beside `mixed`), a mixed line holds no mark of punctuation. Written
    /// as the word `unmarked` after `mixed`. Why: it parts the mixing of sets from the marks no move writes.
    pub unmarked: bool,
    /// [definition; the lead, December 2, the formal thread's G62 of 16:30 UTC] **Moves at every length**
    /// (`athena::world::cross_record_lengths`): where set (only beside `cross`), each move's operand (a close's, a copy's, a reversal's,
    /// a mixed line's) holds `L` items drawn with weight `1/L` over one to forty-eight, none privileged, in place of two to seven. Written
    /// as the word `lengths` after `mixed` (and `unmarked`), only where set. Why: a world whose copies end by their seventh item teaches a
    /// move's length as its draw's count, never as its operand's end, and its moves carry no news for the switch on moves she holds; on
    /// Z5's lined long copies her face ended the line at 0.88 to 0.9997 after the sixth to eighth item where the switch stood at its prior
    /// (GUESS_F1, the read at the separator).
    pub lengths: bool,
    /// [definition; the lead, December 2, Brandon's lens of 18:12 UTC and the formal thread's unfolding record] **Products unfolded**
    /// (`athena::world::unfolded`): where set (only beside `cross`), a product's answer is the chain of its states, each line one division
    /// with remainder of the line above (`839 * 3 + 0 9` … `25179`), a one-place operand's the plain answer. Written as the word
    /// `unfolded` after `lengths`, only where set. Why: her one lock is a written symbol, and her misses at the products are a bit passed
    /// silently through fading stores (27 of 32 missed sums one digit off by one; the held width four of the wrong length in 49 of 51);
    /// a chain whose every line keeps the class puts each computed symbol's operands on the line above it at held lags.
    pub unfolded: bool,
    /// [definition; the lead, December 2, the formal thread's worked chain (the unfolding record §11)] **Products worked**
    /// (`athena::world::worked`): where set (only beside `cross`, never beside `unfolded`), a product's answer is its worked chain, each
    /// step a state, the head's product and the head's sum as the world's plain records, so the head's operands stand where her table
    /// stands. It may stand beside `rules` (whose sentence gives the share). Written as the word `worked` after `unfolded`'s place, only
    /// where set. Why: on the unfolded arm her step's two results
    /// agreed in 5 of 108 teacher-forced lines whose multiplier was 2 or more, where her own plain one-place products agreed in 1,101 of
    /// 1,121: her table answers at a plain record's place and not at a long line's head.
    pub worked: bool,
    /// [definition; the lead, December 2, the formal thread's V1 world (`athena::world::rules_record`)] **Products under the rules that answer
    /// them**: where set (only beside `cross`, never beside `unfolded`), a product's record is the rules world's: the table's
    /// lines, a record a line, then the product `A * m` in a radix drawn three to ten (seven held), as its expression, and its worked chain
    /// in that radix as its answer, so each meeting of the chain is a read of a line above. It may stand beside `worked`, and where both
    /// stand (and `tables` does not) a product's record is the rules world's at an even key and the plain product with its worked chain in
    /// base ten at an odd key, the key being `seed ^ (met + r)` as the region builder forms it. Written as the word `rules` after
    /// `worked`'s place, only where set. Why: evaluation is one step at every grade (carry the line down, find the rule standing in the
    /// passage, write its result in place, pass the overflow up), and radix, alphabet and kind of expression differ only in the rules in
    /// the passage. Why beside `worked` (the lead, December 3, the geometry record §7): her states hold each place of a product as its own
    /// wheel of the ten digits, the wheels of the hundreds and thousands stood in order 0.88 and 0.91 after the worked arm U3 and fell to 0.46
    /// and 0.65 through the four arms after it, none of which wrote worked chains in base ten, so the rules world is kept beside the
    /// chains that built the wheels rather than in their place.
    pub rules: bool,
    /// [definition; the formal thread, December 3, the table world (`athena::world::table_record`)] **Products under a table of drawn
    /// letters**: where set (only beside `cross`, never beside `unfolded` or `worked`), a product's record is the table world's: the table
    /// of letters drawn afresh at the record's key, its expressions with their whole records, and the last question's chain as its answer.
    /// It may stand beside `rules`, and where both stand a product's record is the rules world's at an even key and the table world's at
    /// an odd key, the key being `seed ^ (met + r)` as the region builder forms it. Written as the word `tables` after `rules`'s place,
    /// only where set. Why: no answer of this world stands anywhere but in the table above the question, so a record's value is read from
    /// the passage or it is not had; the rules world still writes arithmetic her stores of base ten answer beside the table.
    pub tables: bool,
    /// [definition; the lead, December 3, the Opus lead's order of 18:55 UTC (the binary diet)] **Arithmetic in radix two beside the
    /// cross world's** (`athena::world::binary_record`): where set (only beside `cross`), a sum's, a difference's or a product's record at
    /// a key the world's mixer picks one time in four (`athena::world::binary_at`; a quarter of each kind's records, beside whatever world
    /// the other words give the rest) is the binary world's of that kind: its operands in radix two, a product's multiplier of two or three places, and its
    /// worked chain in the product's form as its answer. Written as the word `binary` after `tables`'s place, only where set. Why: a
    /// ring over a number's places carries the number's value only where the radix's step is a turn or a reflection of one plane
    /// (atlas `radix.uncoupled-bank-dihedral`), which in radix two holds for the ring of three, and the chain's moves are the same in
    /// every radix; a quarter keeps three of four records of each kind as the line wrote them (`agent-inferred`).
    pub binary: bool,
    /// [definition; the lead, November 30, Brandon's message of 17:46 UTC] **The code world beside the arithmetic**
    /// (`athena::code::record`): where set, the terrain's kinds hold the code world's eight after the arithmetic world's (and the sentence
    /// world's where it stands), each a one-line Python expression and what the interpreter prints, written `>>> EXPRESSION`, a line feed,
    /// the value; under one tension a kind each is held by its own tension. Written as the word `code` last, only where set, and refused
    /// beside two worlds' tensions (`worlds`). Why: arithmetic and code are taken under reinforcement as tension (Brandon, November 21 and 30).
    pub code: bool,
}

/// [definition; [`PassTerrain::kinds`]] Each kind's store (the code it holds, millionths of a bit, and the places that code stands on;
/// its tension is the one over the other), the sites each kind is owed and the count of turns taken, the arithmetic world's kinds first.
///
/// [the run-time thread, November 30 06:50 UTC; `agent-inferred`] **A kind's tension is a store, a kind is owed sites, and every kind
/// has its turn.** The first form (05:27 UTC) held a kind's tension as its last section's reading and a clock a kind that stepped by
/// its places over that reading's share ([`crate::passage::clock_step`]). At a share of a few regions a section a reading stands on
/// one or two records, whose code is nearly nothing on most draws and large on a few, and a rate taken as places over a reading is the
/// readings' harmonic mean, which such a tail holds at its floor: in the arm T6a the sums read 23 millionths of a bit once, the step
/// taken on that reading set their clock some four thousand regions ahead, and they were read once in the 596 sections that followed
/// (the closes three times in 600, the copies three), while the panel's sums fell from 15 to 10 of 16 and the differences, read in 364
/// sections, stood at 15. A clock commits an absence at the weight of the step that took it and nothing read later takes it back; a
/// store emptied at each round of the kinds (the second form, which never ran on the card) still met two planted kinds of one mean
/// seven to one. Three terms, each on the terrain's own counts and none handed in:
/// - **the store** (`codes`, `places`, [`TerrainKinds::charge`]): a reading adds its code and its places, so the tension is the mean
///   over every place held and a record that misses charges its kind by what it cost over what the store stands on; the store holds
///   no more places than the terrain compares in a section (`hold`), its code released in that ratio. Every kind's tension then
///   stands on what the terrain's one tension stood on from November 21, a section's places, and a kind that takes a `1/s` of them
///   forgets in `s` sections: a kind read rarely keeps the misses it needs to be told from nothing, and a kind read often follows its
///   own swing (in T6a the differences' readings rose from 0.047 to 0.41 bits a place and fell to 0.093 across 150-section spans);
/// - **the sites owed** (`owed`, [`TerrainKinds::grant`]): a section's share is granted among the kinds by their weights as they
///   stand at that section, and a region is taken where its kind is owed its sites, so a kind's rate is the mean over sections of
///   its share (no step commits it) and a share under one region is met when its grants reach one;
/// - **the turn** (`turn`, [`TerrainKinds::turn_kind`]): a section's first grant brings the kind whose turn it is to its region's
///   sites, one kind a section in order, so every kind is read once a round whatever its store says: a store holds by upkeep, and a
///   tension no reading renews is no reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TerrainKinds {
    /// The code each kind's store holds, millionths of a bit; a store that stands on no place (a founded one) holds its tension here.
    pub codes: Vec<u128>,
    /// The places each kind's code stands on.
    pub places: Vec<u64>,
    /// The sites each kind is owed.
    pub owed: Vec<u64>,
    /// The turns taken: the next section's first grant goes to the kind `turn mod K`.
    pub turn: u64,
}

impl TerrainKinds {
    /// Stores founded at these tensions: each stands on no place, no kind is owed a site and no turn is taken.
    pub fn founded(tensions: &[u64]) -> Self {
        Self { codes: tensions.iter().map(|&t| u128::from(t)).collect(), places: vec![0; tensions.len()], owed: vec![0; tensions.len()], turn: 0 }
    }

    /// Kind `k`'s tension, millionths of a bit a place: its code over its places, floored (a founded store's code is its tension).
    pub fn tension(&self, k: usize) -> u64 {
        u64::try_from(self.codes[k] / u128::from(self.places[k].max(1))).unwrap_or(u64::MAX)
    }

    /// Every kind's tension, in order.
    pub fn tensions(&self) -> Vec<u64> {
        (0..self.codes.len()).map(|k| self.tension(k)).collect()
    }

    /// Each kind's weight in the terrain's share and their sum: its tension (one where it reads none, so a kind is never left) over its
    /// stream's count of kinds, on the streams' common multiple, `streams` the count of kinds of each stream in order (the worlds where
    /// the terrain holds one tension a world, every kind as one stream otherwise). `None` where the counts do not sum to the kinds'.
    pub fn weights(&self, streams: &[usize]) -> Option<(Vec<u128>, u128)> {
        if streams.contains(&0) || streams.iter().sum::<usize>() != self.codes.len() {
            return None;
        }
        let gcd = |mut a: usize, mut b: usize| {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        };
        let common = streams.iter().fold(1usize, |l, &k| l / gcd(l, k) * k);
        let quota = streams.iter().flat_map(|&k| std::iter::repeat_n((common / k) as u128, k));
        let weights: Vec<u128> = quota.zip(self.tensions()).map(|(q, t)| q * u128::from(t.max(1))).collect();
        let sum = weights.iter().sum();
        Some((weights, sum))
    }

    /// The kind whose turn it is: a section's first grant brings it to its region's sites.
    pub fn turn_kind(&self) -> usize {
        (self.turn % self.codes.len().max(1) as u64) as usize
    }

    /// A reading of kind `k`, `code` millionths of a bit over `places` places, charges its store. The store first keeps no more than
    /// `hold` places, its code released in that ratio (floored: what a store forgets), then takes the reading's code and places whole.
    /// No place, no charge.
    pub fn charge(&mut self, k: usize, code: u128, places: u64, hold: u64) {
        if places == 0 {
            return;
        }
        let held = self.places[k].min(hold);
        // a founded store stands on no place, so its code is no code a reading joins; a store within its hold keeps its code whole
        let kept = if self.places[k] == 0 {
            0
        } else if held == self.places[k] {
            self.codes[k]
        } else {
            self.codes[k].saturating_mul(u128::from(held)) / u128::from(self.places[k])
        };
        (self.codes[k], self.places[k]) = (kept.saturating_add(code), held.saturating_add(places));
    }

    /// A section's share of `sites` granted. The kind whose turn it is first takes what its region's `need` stands over what it is
    /// owed, as far as the share reaches; the rest goes to every kind by its weight, floored, and the sites the floors leave one each
    /// to the kinds of largest remainder (the first of those that stand together), so no site of a share is lost.
    pub fn grant(&mut self, sites: u64, need: u64, weights: &(Vec<u128>, u128)) {
        let turn = self.turn_kind();
        let first = need.saturating_sub(self.owed[turn]).min(sites);
        self.owed[turn] += first;
        let (rest, sum) = (u128::from(sites - first), weights.1.max(1));
        let mut parts: Vec<(u128, usize)> = Vec::with_capacity(weights.0.len());
        let mut given = 0u128;
        for (k, &w) in weights.0.iter().enumerate() {
            let part = rest.saturating_mul(w);
            self.owed[k] += u64::try_from(part / sum).unwrap_or(0);
            given += part / sum;
            parts.push((part % sum, k));
        }
        parts.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        for &(_, k) in parts.iter().take(usize::try_from(rest.saturating_sub(given)).unwrap_or(0)) {
            self.owed[k] += 1;
        }
    }

    /// The kind owed the most among those `open`, the first of those that stand together; `None` where none is open.
    pub fn most_owed(&self, open: &[bool]) -> Option<usize> {
        (0..self.owed.len()).filter(|&k| open.get(k) == Some(&true)).max_by_key(|&k| (self.owed[k], std::cmp::Reverse(k)))
    }

    /// Each stream's tension: the mean of its kinds', floored.
    pub fn means(&self, streams: &[usize]) -> Vec<u64> {
        let tensions = self.tensions();
        let mut at = 0usize;
        streams
            .iter()
            .map(|&k| {
                let sum: u128 = tensions[at..at + k].iter().map(|&t| u128::from(t)).sum();
                at += k;
                u64::try_from(sum / k.max(1) as u128).unwrap_or(u64::MAX)
            })
            .collect()
    }
}

impl PassTerrain {
    pub fn to_line(&self) -> String {
        format!("terrain {} {} {} {}{}{}", self.records, self.met, self.tension_world, self.tension_passage, if self.suffix { " suffix" } else if self.strand { " strand" } else { "" }, if self.sentences { if self.plain { " sentences plain" } else { " sentences" } } else { "" }) + &self.worlds.map_or(String::new(), |(t, m)| format!(" worlds {t} {m}"))
            + &self.kinds.as_ref().map_or(String::new(), |k| {
                let join = |v: Vec<String>| v.join(" ");
                format!(" kinds {} over {} owed {} turn {}", join(k.codes.iter().map(u128::to_string).collect()), join(k.places.iter().map(u64::to_string).collect()), join(k.owed.iter().map(u64::to_string).collect()), k.turn)
            })
            + if self.answers { " answers" } else { "" }
            + if self.drawn { " drawn" } else { "" }
            + if self.cross { " cross" } else { "" }
            + if self.shown { " shown" } else { "" }
            + if self.mixed { " mixed" } else { "" }
            + if self.unmarked { " unmarked" } else { "" }
            + if self.lengths { " lengths" } else { "" }
            + if self.unfolded { " unfolded" } else { "" }
            + if self.worked { " worked" } else { "" }
            + if self.rules { " rules" } else { "" }
            + if self.tables { " tables" } else { "" }
            + if self.binary { " binary" } else { "" }
            + if self.wide { " wide" } else { "" }
            + if self.products { " products" } else { "" }
            + if self.code { " code" } else { "" }
    }

    pub fn from_line(line: &str) -> Result<Self> {
        let (line, code) = match line.strip_suffix(" code") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, products) = match line.strip_suffix(" products") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, wide) = match line.strip_suffix(" wide") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, binary) = match line.strip_suffix(" binary") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, tables) = match line.strip_suffix(" tables") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, rules) = match line.strip_suffix(" rules") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, worked) = match line.strip_suffix(" worked") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, unfolded) = match line.strip_suffix(" unfolded") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, lengths) = match line.strip_suffix(" lengths") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, unmarked) = match line.strip_suffix(" unmarked") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, mixed) = match line.strip_suffix(" mixed") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, shown) = match line.strip_suffix(" shown") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, cross) = match line.strip_suffix(" cross") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, drawn) = match line.strip_suffix(" drawn") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, answers) = match line.strip_suffix(" answers") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, kinds) = match line.rsplit_once(" kinds ") {
            Some((l, k)) => {
                let bad = TowerError::Refused("a terrain's kinds that are not `kinds C₀ … over N₀ … owed O₀ … turn R`, a code, its places and the sites owed a kind");
                let counts = |words: &str| words.split(' ').map(|x| x.parse::<u64>().map_err(|_| bad.clone())).collect::<Result<Vec<u64>>>();
                let (codes, rest) = k.split_once(" over ").ok_or_else(|| bad.clone())?;
                let (places, rest) = rest.split_once(" owed ").ok_or_else(|| bad.clone())?;
                let (owed, turn) = rest.split_once(" turn ").ok_or_else(|| bad.clone())?;
                let codes: Vec<u128> = codes.split(' ').map(|x| x.parse::<u128>().map_err(|_| bad.clone())).collect::<Result<_>>()?;
                let (places, owed) = (counts(places)?, counts(owed)?);
                if places.len() != codes.len() || owed.len() != codes.len() {
                    return Err(bad);
                }
                (l, Some(TerrainKinds { codes, places, owed, turn: turn.parse::<u64>().map_err(|_| bad.clone())? }))
            }
            None => (line, None),
        };
        let (line, worlds) = match line.rsplit_once(" worlds ") {
            Some((l, w)) => {
                let v: Vec<u64> = w.split(' ').map(|x| x.parse::<u64>().map_err(|_| TowerError::Refused("a terrain's worlds that are not two counts"))).collect::<Result<_>>()?;
                let [t, m] = v[..] else { return refuse("a terrain's worlds that are not two counts") };
                (l, Some((t, m)))
            }
            None => (line, None),
        };
        let (line, plain) = match line.strip_suffix(" sentences plain") {
            Some(l) => (l, true),
            None => (line, false),
        };
        let (line, sentences) = match line.strip_suffix(" sentences") {
            Some(l) => (l, true),
            None => (line, plain),
        };
        let w: Vec<&str> = line.split(' ').collect();
        let n = |w: &str| w.parse::<u64>().map_err(|_| TowerError::Refused("a terrain's count that is not a count"));
        if !(w.len() == 5 || (w.len() == 6 && (w[5] == "suffix" || w[5] == "strand"))) || w[0] != "terrain" {
            return refuse("a terrain line that is not `terrain RECORDS MET T_W T_P [suffix|strand] [sentences [plain]] [worlds T_S MET_S] [kinds C₀ … over N₀ … owed O₀ … turn R [answers]] [drawn] [cross [shown] [mixed [unmarked]] [lengths] [unfolded|worked [rules]|[rules] [tables]] [binary]] [wide] [products] [code]`");
        }
        let t = Self { records: n(w[1])?, met: n(w[2])?, tension_world: n(w[3])?, tension_passage: n(w[4])?, suffix: w.get(5) == Some(&"suffix"), strand: w.get(5) == Some(&"strand"), sentences, plain, worlds, drawn, kinds, answers, cross, wide, shown, products, mixed, unmarked, lengths, unfolded, worked, rules, tables, binary, code };
        if t.answers && t.kinds.is_none() {
            return refuse("a terrain read at its answers with no tension a kind");
        }
        if t.worlds.is_some() && !t.sentences {
            return refuse("a terrain's worlds with no sentence world");
        }
        if t.records == 0 {
            return refuse("a terrain of no records a region");
        }
        if t.wide && t.cross {
            return refuse("a terrain of wide products beside the cross world, which holds them");
        }
        if t.products && (t.cross || t.wide) {
            return refuse("a terrain of products alone beside the cross or the wide world");
        }
        if t.code && t.worlds.is_some() {
            return refuse("the code world beside two worlds' tensions");
        }
        if t.unmarked && !t.mixed {
            return refuse("unmarked mixed lines with no mixed lines");
        }
        if t.lengths && !t.cross {
            return refuse("moves at every length with no cross world");
        }
        if t.unfolded && !t.cross {
            return refuse("unfolded products with no cross world");
        }
        if t.worked && (!t.cross || t.unfolded) {
            return refuse("worked products with no cross world, or beside unfolded ones");
        }
        if t.rules && (!t.cross || t.unfolded) {
            return refuse("the rules world's products with no cross world, or beside unfolded ones");
        }
        if t.tables && (!t.cross || t.unfolded || t.worked) {
            return refuse("the table world's products with no cross world, or beside unfolded or worked ones");
        }
        if t.binary && !t.cross {
            return refuse("the binary world's arithmetic with no cross world");
        }
        if t.mixed && !t.cross {
            return refuse("a cross world's mixed lines with no cross world");
        }
        if t.shown && !t.cross {
            return refuse("a cross world's pair shown with no cross world");
        }
        if t.drawn && (t.records < 2 || !t.records.is_power_of_two()) {
            return refuse("a terrain whose drawn count is not bounded by a power of two, two or more");
        }
        Ok(t)
    }

    /// [definition; [`PassTerrain::drawn`]] **The count of records of the region whose first record is the `met`th**: `records` where the
    /// count is not drawn; where it is, a stretch's context draw at least one over the octaves under `records`
    /// ([`crate::passage::lengths_of`], keyed apart from the passage's own draws), `2^o + u` with `o` uniform over the `log₂ records`
    /// octaves and `u` uniform under `2^o`.
    pub fn region_records(&self, seed: u64, met: u64) -> u64 {
        if !self.drawn {
            return self.records;
        }
        crate::passage::lengths_of(seed ^ TERRAIN_COUNT_KEY, met, 1, u64::from(self.records.trailing_zeros())).0
    }

    /// [definition; [`PassTerrain::drawn`]] **The kind of the region whose first record is the `met`th**, of `kinds`: the regions' turn
    /// `(met / records) mod kinds` where the count is not drawn, and a keyed draw at that record where it is.
    pub fn region_kind(&self, seed: u64, met: u64, kinds: u64) -> u64 {
        if !self.drawn {
            return (met / self.records) % kinds;
        }
        crate::passage::mix(seed ^ TERRAIN_KIND_KEY, met) % kinds
    }

    /// The sites of a section of `sites` the terrain takes: `sites · T_w / (T_w + T_p)`, floored, or half where it has no reading.
    pub fn share(&self, sites: u64) -> u64 {
        if self.worlds.is_some() {
            let (a, s) = self.world_shares(sites);
            return a + s;
        }
        let (w, p) = (u128::from(self.tension_world), u128::from(self.tension_passage));
        if w + p == 0 { sites / 2 } else { u64::try_from(u128::from(sites) * w / (w + p)).unwrap_or(sites) }
    }

    /// [definition; [`PassTerrain::worlds`]] Each world's sites of a section, `sites · T_k / (T_p + T_a + T_s)`, floored (the arithmetic
    /// world's, then the sentence world's), or a quarter each where nothing has been read; none for the sentence world where the terrain
    /// holds one tension.
    pub fn world_shares(&self, sites: u64) -> (u64, u64) {
        let Some((ts, _)) = self.worlds else { return (self.share(sites), 0) };
        let (a, s, p) = (u128::from(self.tension_world), u128::from(ts), u128::from(self.tension_passage));
        if a + s + p == 0 {
            return (sites / 4, sites / 4);
        }
        let part = |k: u128| u64::try_from(u128::from(sites) * k / (a + s + p)).unwrap_or(sites);
        (part(a), part(s))
    }
}

/// [definition; the lead, November 23, an act answered in kind] **The terrain's world**: a world whose slice is this name answers her acts
/// on the terrain's records ([`PassTerrain`]) in place of a slice's stretches (`athena`'s `set-world ... terrain EVERY RECORDS RUN`); no
/// slice of a store bears it. Its records count is one or more: it is a world of records, never a draft world.
pub const TERRAIN_WORLD: &str = "terrain";

/// [definition; agent-inferred, November 16, the theory thread's Build B of 18:58 UTC, the friction record §3 and §5] **A world joined at the
/// pass's boundary**: a receiver outside the machine that answers the field's own act. One stretch in `every` of the slice `slice` (keyed by
/// the stretch's count) becomes an act: its last `records` whole lines are the prompt, the field releases `run` places after them (its
/// draft), and the world appends its reaction to the draft, which is the only part of the region compared; the prompt and the draft are
/// known context, never a target. The world's law (what it answers) is terrain at the exterior, never the machine's: the machine meets
/// only the bytes it returns. Written after the slices as `world SLICE EVERY RECORDS RUN`, only where set, so every state without one reads
/// and writes byte for byte as before. Why in the state: which acts the world answers is law, carried in the learner's state (CLAUDE.md,
/// November 8).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PassWorld {
    pub slice: String,
    pub every: u64,
    /// [definition; the lead, November 23; `agent-inferred`] Zero: **a draft world**. Its act is
    /// the stretch itself: the field drafts the stretch's last `run` places from the places before them, and the stretch is read by two
    /// streams with the draft in its known stream and the passage's own symbols what every place is compared with
    /// ([`crate::field::Region::targets`]). The passage's symbol at a drafted place is no function of the draft, so the draft carries no
    /// news of what it is compared with and that comparison's least code is reached by ignoring the draft (atlas
    /// `receipt.unanswered-act-is-discounted`, Lean `HNN/AnsweredAct`; the formal thread, November 23): the draft world is no answered
    /// act, which is the path of `records` of one or more above. The release draws at the field's own temperature. With `refine` unset
    /// the draft is the writer's, one place a read; set, it is drawn whole from one read of the field and reopened `refine` times, the
    /// release's runs ([`Constitution::sample_runs`]; the record of November 23 on her drafts, §4: a place a read priced a draft at `run` reads; Brandon, 19:49Z: grading her drafts
    /// against the passage is not play, which has no right answer and is answered in kind).
    pub records: u64,
    pub run: u64,
    /// [definition; theory, November 16 20:39Z] Whether each act's draft is redrawn once after its predicted reaction is drawn
    /// ([`Constitution::refine_drafts`]): one where it is, written as a fifth word of the clause only where set, so a clause without it reads
    /// and writes as before.
    pub refine: u64,
}

/// A slice's place in a pass ([`StorePass`]): its name, the piece it stands in, its cursor in that piece and its places taken.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PassSlice {
    pub name: String,
    pub piece: u64,
    pub cursor: u64,
    pub taken: u64,
}

impl StorePass {
    /// The pass as its line: `pass ROLE STORE_SHA256 STRETCHES LEAST OCTAVES PAIRS SITES`, the word `own` where the states are the field's
    /// own, and, for each slice in order, `NAME PIECE CURSOR TAKEN`.
    pub fn to_line(&self) -> String {
        let slices: String = self.slices.iter().map(|s| format!(" {} {} {} {}", s.name, s.piece, s.cursor, s.taken)).collect();
        let own = if self.own { " own" } else { "" };
        let world = self.world.as_ref().map_or(String::new(), |w| {
            let refine = if w.refine > 0 { format!(" {}", w.refine) } else { String::new() };
            format!(" world {} {} {} {}{refine}", w.slice, w.every, w.records, w.run)
        });
        let frontier = if self.frontier > 0 { format!(" frontier {}{}", self.frontier, if self.strand { " strand" } else if self.before { " before" } else { "" }) + if self.past { " past" } else { "" } + if self.second { " second" } else { "" } } else { String::new() };
        format!("pass {} {} {} {} {} {} {}{own}{slices}{world}{frontier}", self.role, self.store, self.stretches, self.least, self.octaves, self.pairs, self.sites)
    }

    /// The pass read from its line ([`StorePass::to_line`]).
    pub fn from_line(line: &str) -> Result<Self> {
        let mut all: Vec<&str> = line.split(' ').collect();
        // The known streams' word, where set, is the line's last, after the frontier's clause (a line's last word is otherwise a count).
        // The word `second`, where set, stands last; the word `past`, where set, last before it, after the frontier's reading.
        let second = all.len() >= 12 && all[all.len() - 1] == "second" && (all[all.len() - 4] == "frontier" || (all.len() >= 13 && all[all.len() - 2] == "past" && all[all.len() - 5] == "frontier"));
        if second {
            all.truncate(all.len() - 1);
        }
        let past = all.len() >= 12 && all[all.len() - 1] == "past" && all[all.len() - 4] == "frontier";
        if past {
            all.truncate(all.len() - 1);
        }
        let reading = |word: &str| all.len() >= 11 && all[all.len() - 1] == word && all[all.len() - 3] == "frontier";
        let (before, strand) = (reading("before"), reading("strand"));
        if before || strand {
            all.truncate(all.len() - 1);
        }
        if (past || second) && !before && !strand {
            return refuse("a pass whose word `past` or `second` follows no one-sided reading of the frontier");
        }
        // The frontier's clause, where set, is the line's last two words, opened by the word `frontier` (no slice is named `frontier`, and
        // the word before a line's last is otherwise a count).
        let frontier = if all.len() >= 10 && all[all.len() - 2] == "frontier" {
            let share = all[all.len() - 1].parse::<u64>().map_err(|_| TowerError::Refused("a frontier's share that is not a count"))?;
            if share == 0 || share > 8 {
                return refuse("a frontier's share that is not one to eight of every eight stretches");
            }
            all.truncate(all.len() - 2);
            share
        } else {
            0
        };
        // The world's clause, where set, is the line's last five words, opened by the word `world` (no slice is named `world`).
        let (words, world_words) = if all.len() >= 13 && all[all.len() - 5] == "world" {
            (&all[..all.len() - 5], Some(&all[all.len() - 4..]))
        } else if all.len() >= 14 && all[all.len() - 6] == "world" {
            (&all[..all.len() - 6], Some(&all[all.len() - 5..]))
        } else {
            (&all[..], None)
        };
        // The word `own` stands ninth with four words a slice after it; with it absent the slices begin ninth. The two counts differ by one
        // modulo four, so no slice's name is read as the word.
        let own = words.len() >= 9 && words[8] == "own" && (words.len() - 9) % 4 == 0;
        let from = if own { 9 } else { 8 };
        if words.len() < 8 || words[0] != "pass" || (words.len() - from) % 4 != 0 {
            return refuse("a pass line that is not `pass ROLE STORE STRETCHES LEAST OCTAVES PAIRS SITES [own]` and four words a slice");
        }
        let n = |w: &str| w.parse::<u64>().map_err(|_| TowerError::Refused("a pass's count that is not a count"));
        let word = |w: &str| if !w.is_empty() && w.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') { Ok(w.to_string()) } else { refuse("a pass's name that is not a word") };
        if words[2].len() != 64 || !words[2].bytes().all(|b| b.is_ascii_hexdigit()) {
            return refuse("a pass's store that is not a SHA-256");
        }
        let slices = words[from..].chunks(4).map(|c| Ok(PassSlice { name: word(c[0])?, piece: n(c[1])?, cursor: n(c[2])?, taken: n(c[3])? })).collect::<Result<Vec<_>>>()?;
        if slices.iter().any(|s| s.name == "world" || s.name == "frontier" || s.name == "before" || s.name == "strand" || s.name == "past" || s.name == "second") {
            return refuse("a pass with a slice named `world`, `frontier`, `before`, `strand`, `past` or `second`, the words of the pass's clauses");
        }
        let world = match world_words {
            Some(w) => Some(PassWorld { slice: word(w[0])?, every: n(w[1])?, records: n(w[2])?, run: n(w[3])?, refine: w.get(4).map(|r| n(r)).transpose()?.unwrap_or(0) }),
            None => None,
        };
        if let Some(w) = &world {
            if w.every == 0 || w.run == 0 || (w.records > 0 && w.refine > 1) || world_words.is_some_and(|ww| ww.len() == 5 && w.refine == 0) || !(slices.iter().any(|s| s.name == w.slice) || (w.slice == TERRAIN_WORLD && w.records > 0)) {
                return refuse("a world whose share or run is zero, a world of records that refines past once, or a world whose slice is not the pass's");
            }
        }
        let pass = Self { role: word(words[1])?, store: words[2].to_string(), stretches: n(words[3])?, least: n(words[4])?, octaves: n(words[5])?, pairs: n(words[6])?, sites: n(words[7])?, own, slices, world, frontier, before, strand, past, second, terrain: None, slice_tension: None, slice_clock: None, slice_walk: None, slice_trail: None, joined: false, joined_whole: false };
        if pass.least == 0 || pass.octaves == 0 || pass.pairs == 0 || pass.sites == 0 {
            return refuse("a pass whose least context, octaves or bounds are zero");
        }
        Ok(pass)
    }
}

/// [definition; the lead, November 21, E5 of #1088; re-founded November 22] A learner's lattice ([`Learner::lattice`]): each family's unit,
/// the standing spread of its whole words (read part plus rest), the root mean square of a save's end less the mean of the states since the
/// save before, on `2^(−MATERIAL_BITS)` whatever the family's grain (zero for a family that did not move), one a family of
/// [`Constitution::families_all`]; and each entry's rest under its read part, on its family's grain.
/// A family of spread `σ` reads its entries on the power of two one place under `σ`'s own ([`Lattice::places`]): the static rent of a place
/// is `R (u/σ)² / 12` (the record's §3) and a store that jitters by `σ ≥ u` is read without bias (its frozen error, §6, under `10^(−9)` of a
/// grain), so one place under is under a 48th of the store's own heat; a family that did not move is read whole.
/// [definition; the run-time thread, November 30] **The window is the lattice's own** ([`LatticeWindow`]): where set, the states the
/// spread is read against are counted in the learner's state, the lattice is re-founded when that count closes
/// ([`Learner::lattice_tick`]), and a save is a write. Where it is not set the trainer re-founds at its saves, as built on November 22.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lattice {
    pub spread: Vec<u64>,
    pub rest: Vec<i32>,
    pub window: Option<LatticeWindow>,
}

/// [definition; the run-time thread, November 30] **The lattice's window**: `every`, the count of sections a spread is read over, and the
/// whole words' sum over the states met since the lattice was last re-founded (fewer than `every`). Carried in the learner's text as one
/// trailing line after the lattice's two, `lattice_window EVERY STATES` and then one sum an entry where a state has joined.
/// Reason: the spread is a save's end less the mean of the states since the save before, and for a store that walks that difference
/// grows as the root of the window (`Σ_(j<N) (j/N)² = (N − 1)(2N − 1)/(6N)` steps' variances, Lean `HNN/LatticeWindow`), so the count
/// of sections between two saves set every family's unit: the line's laps, saved every 1,000 sections, read their first family at 9
/// places, and arms from the same states read it at 11 saved every 100 and at 10 saved every 200, and two runs of the same state and
/// sections that differed in their saves alone trained apart from the first section after a save (the lead's logs of November 30).
/// A save is plumbing and changes no bit; a window is law and is carried here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatticeWindow {
    pub every: u64,
    pub mean: MaterialMean,
}

impl LatticeWindow {
    /// The window of `every` sections opened over a material of `entries`: no state joined.
    pub fn open(every: u64, entries: usize) -> Self {
        Self { every, mean: MaterialMean::new(entries) }
    }
}

/// [definition; the lead, November 22] **Each family's standing spread**: the root mean square of `end − mean` over its entries, each
/// difference on `2^(−MATERIAL_BITS)` (a family on a coarser grain shifted up), rounded down; one a family of `families`.
pub fn family_spreads(families: &[(usize, usize, u32)], end: &[i64], mean: &[i64]) -> Vec<u64> {
    families
        .iter()
        .map(|&(start, n, grain)| {
            if n == 0 {
                return 0;
            }
            let up = MATERIAL_BITS.saturating_sub(grain);
            let sq: u128 = (start..start + n).map(|i| { let d = (i128::from(end[i]) - i128::from(mean[i])).unsigned_abs() << up; d * d }).sum();
            u64::try_from((sq / n as u128).isqrt()).unwrap_or(u64::MAX)
        })
        .collect()
}

impl Lattice {
    /// The lattice of a grown learner: `spread` a family and `rest` an entry of the grown field, and this lattice's window opened again
    /// over the grown material (a growth changes what the sums are over, so the count begins at the growth).
    pub fn grown(&self, spread: Vec<u64>, rest: Vec<i32>) -> Self {
        let window = self.window.as_ref().map(|w| LatticeWindow::open(w.every, rest.len()));
        Self { spread, rest, window }
    }

    /// Each family's places below the point, one place under its spread's own power of two (`MATERIAL_BITS − ⌊log₂ σ⌋ + 1`, `σ` on
    /// `2^(−MATERIAL_BITS)`), and `None` for a family with no spread, read whole.
    pub fn places(&self) -> Vec<Option<u32>> {
        self.spread.iter().map(|&s| (s > 0).then(|| (MATERIAL_BITS + 1).saturating_sub(s.ilog2()))).collect()
    }

    /// Each entry's places dropped below its family's grain: `grain − L` where the lattice is coarser than the grain, else zero.
    pub(crate) fn drops(&self, families: &[(usize, usize, u32)], len: usize) -> Vec<u32> {
        let mut drop = vec![0u32; len];
        for (&(start, n, grain), places) in families.iter().zip(self.places()) {
            drop[start..start + n].fill(places.map_or(0, |p| grain.saturating_sub(p)));
        }
        drop
    }

    /// The deposit under the lattice: every entry's read part and rest summed, the read part set to the nearest lattice point, the rest kept.
    fn settle(&mut self, families: &[(usize, usize, u32)], material: &mut dyn Iterator<Item = &mut i32>, len: usize) -> Result<()> {
        let drops = self.drops(families, len);
        for ((v, r), &q) in material.zip(self.rest.iter_mut()).zip(&drops) {
            if q == 0 {
                // A family read whole holds no rest: what it held joins the read part.
                *v = i32::try_from(i128::from(*v) + i128::from(*r)).map_err(|_| TowerError::Refused("a read part past its 32-bit word"))?;
                *r = 0;
                continue;
            }
            let full = i128::from(*v) + i128::from(*r);
            let read = release(full, q) << q;
            *v = i32::try_from(read).map_err(|_| TowerError::Refused("a read part past its 32-bit word"))?;
            *r = i32::try_from(full - read).map_err(|_| TowerError::Refused("a lattice's rest past its word"))?;
        }
        Ok(())
    }
}

impl Learner {
    /// [definition; the lead, November 22, the second precision pass] **The learner's whole words**: each entry's read part plus its rest
    /// ([`Learner::lattice`]), or its material where no lattice is set.
    pub fn whole_material(&self) -> Vec<i64> {
        match &self.lattice {
            Some(l) => self.field.material().zip(&l.rest).map(|(&v, &r)| i64::from(v) + i64::from(r)).collect(),
            None => self.field.material().map(|&v| i64::from(v)).collect(),
        }
    }

    /// [definition; the lead, November 24] **The learner with its lattice folded back into its material**: every entry its whole word (read
    /// part and rest summed), no lattice set, every other line kept, so a growth that refuses a lattice can found its parts and the lattice
    /// be founded again after it ([`Learner::with_lattice_from`]). Refused where a whole word passes the material's 32-bit carrier.
    pub fn unlatticed(&self) -> Result<Self> {
        let mut out = self.clone();
        if self.lattice.is_none() {
            return Ok(out);
        }
        let whole = self.whole_material();
        for (slot, &v) in out.field.material_mut().zip(&whole) {
            *slot = i32::try_from(v).map_err(|_| TowerError::Refused("a whole word past the material's 32-bit carrier"))?;
        }
        out.lattice = None;
        out.last = None;
        Ok(out)
    }

    /// [definition; the lead, November 22, the second precision pass (G-R5)] **The learner whose forward reads each family's read part on a
    /// lattice one place under its own spread** ([`Lattice`]), the spread read from this state as a save's end and `mean`'s whole words as the
    /// mean of the states before it: every entry split into its read part and its rest, so the whole word is this state's and every face
    /// reads the read part. Every other line is kept. Refused where a lattice is set or on a mean of another material.
    pub fn with_lattice_from(&self, mean: &Learner) -> Result<Self> {
        if self.lattice.is_some() {
            return refuse("a learner whose forward already reads a lattice");
        }
        let len = self.field.material_len();
        if mean.field.material_len() != len {
            return refuse("a lattice founded from a mean of another material");
        }
        let mut out = self.clone();
        let families = out.field.families_all();
        let mut lattice = Lattice { spread: family_spreads(&families, &self.whole_material(), &mean.whole_material()), rest: vec![0; len], window: None };
        lattice.settle(&families, &mut out.field.material_mut(), len)?;
        out.lattice = Some(lattice);
        out.last = None;
        Ok(out)
    }

    /// [definition; the lead, November 22, the second precision pass (the record's §7: "the lattice is re-founded at a save where the spread
    /// has moved a place, and `settle` conserves across it")] **The lattice re-founded at a save**: each family's spread read from this
    /// state's whole words against `mean_whole` (the whole words' mean of the states since the save before); a family whose spread's power
    /// of two moved (or which began or ceased to move) takes the new spread, and its entries are settled on the new lattice, each read part
    /// and rest summed and split again, so every whole word is kept. Returns the families re-founded; none where no lattice is set.
    pub fn refound_lattice(&mut self, mean_whole: &[i64]) -> Result<usize> {
        let whole = self.whole_material();
        let families = self.field.families_all();
        let len = self.field.material_len();
        let Some(lattice) = self.lattice.as_mut() else { return Ok(0) };
        if mean_whole.len() != len {
            return refuse("a lattice re-founded from a mean of another material");
        }
        let fresh = family_spreads(&families, &whole, mean_whole);
        let place = |s: u64| (s > 0).then(|| s.ilog2());
        let moved: Vec<usize> = (0..families.len()).filter(|&k| place(fresh[k]) != place(lattice.spread[k])).collect();
        if moved.is_empty() {
            return Ok(0);
        }
        for &k in &moved {
            lattice.spread[k] = fresh[k];
        }
        let drops = lattice.drops(&families, len);
        let mut chosen = vec![false; len];
        for &k in &moved {
            let (start, n, _) = families[k];
            chosen[start..start + n].fill(true);
        }
        for (((v, r), &q), _) in self.field.material_mut().zip(lattice.rest.iter_mut()).zip(&drops).zip(&chosen).filter(|(_, c)| **c) {
            let full = i128::from(*v) + i128::from(*r);
            let read = if q == 0 { full } else { release(full, q) << q };
            *v = i32::try_from(read).map_err(|_| TowerError::Refused("a read part past its 32-bit word"))?;
            *r = i32::try_from(full - read).map_err(|_| TowerError::Refused("a lattice's rest past its word"))?;
        }
        self.last = None;
        Ok(moved.len())
    }

    /// [definition; the run-time thread, November 30] **The learner whose lattice holds its own window** ([`LatticeWindow`]): `Some(every)`
    /// opens a window of `every` sections with no state joined, `None` takes the window off (the trainer then re-founds at its saves);
    /// every other line is kept. Refused without a lattice and for a window of no section.
    pub fn with_lattice_window(&self, every: Option<u64>) -> Result<Self> {
        let mut out = self.clone();
        let len = out.field.material_len();
        let Some(lattice) = out.lattice.as_mut() else { return refuse("a lattice's window on a learner with no lattice") };
        if every == Some(0) {
            return refuse("a lattice's window of no section");
        }
        lattice.window = every.map(|e| LatticeWindow::open(e, len));
        Ok(out)
    }

    /// [definition; the run-time thread, November 30] **A section's tick of the lattice's window**, taken once after each section's
    /// deposit: the whole words join the window's sum, and where the window then holds its `every` states the lattice is re-founded
    /// from their mean ([`Learner::refound_lattice`]) and the window opens again. Returns the families re-founded where the window
    /// closed, and `None` otherwise and where no window is set. The clock is the state's: a run cut at any section and taken up from
    /// its saved text goes on to the same bits, and from a state whose window is open at zero a window of `K` sections gives the
    /// bits the trainer's saves every `K` sections gave.
    pub fn lattice_tick(&mut self) -> Result<Option<usize>> {
        if self.lattice.as_ref().is_none_or(|l| l.window.is_none()) {
            return Ok(None);
        }
        let whole = self.whole_material();
        let len = self.field.material_len();
        let Some(window) = self.lattice.as_mut().and_then(|l| l.window.as_mut()) else { return Ok(None) };
        window.mean.join(len, whole.into_iter())?;
        if (window.mean.states() as u64) < window.every {
            return Ok(None);
        }
        let values = window.mean.values()?;
        *window = LatticeWindow::open(window.every, len);
        Ok(Some(self.refound_lattice(&values)?))
    }

    /// [measurement; the lead, November 21, the precision pass's G-W4] The deposit's two moments, one entry each for the material: a reading.
    pub fn moments(&self) -> (&[i128], &[i128]) {
        (&self.first, &self.second)
    }

    /// The learner of a field founded on its declared key stream (the founding read
    /// [`Declaration::founding_draws`] draws).
    pub fn new(field: Constitution, rate_bits: u32) -> Self {
        let len = field.material_len();
        let drawn = 4 * field.declaration.founding_draws();
        Self { field, first: vec![0; len], second: vec![0; len], rate_bits, drawn, laps: 0, held: None, read_held: false, rate_parts: None, own_rates: None, leak: None, budget: None, last: None, pass: None, remainder: None, carried: None, lattice: None }
    }

    /// Whether a deposited step is held for the next regions' read.
    pub fn holds_step(&self) -> bool {
        self.held.is_some()
    }

    /// The held step read on `regions` without a deposit: the faces of `regions` under the
    /// material that stands after the read, and the read (`None` when no step was held).
    pub fn read_step_on(&mut self, regions: &[Region], realization: &mut dyn Realization) -> Result<(Vec<Vec<Option<TowerFace>>>, Option<Next>)> {
        let (faces, _, next) = self.open(regions, realization, false)?;
        Ok((faces, next))
    }

    /// The opening read of `regions` (with the covector when `returning`), after the held step,
    /// if any, is read on them ([`Learner::next_scale`]): the material before it and the
    /// stepped material read first, the material that stands decided, and the opening read read
    /// on it (a read already made is not made again).
    pub(crate) fn open(&mut self, regions: &[Region], realization: &mut dyn Realization, returning: bool) -> Result<(Vec<Vec<Option<TowerFace>>>, Option<Vec<i128>>, Option<Next>)> {
        let Some(held) = self.held.take() else {
            return if returning {
                let (faces, g) = realization.read_and_return(&self.field, regions)?;
                Ok((faces, Some(g), None))
            } else {
                Ok((realization.read_faces(&self.field, regions)?, None, None))
            };
        };
        let mut before = self.field.clone();
        for (slot, &q) in before.material_mut().zip(&held.step) {
            *slot = fit32(*slot as i128 + release(q, held.halvings), "a held step's material outgrew its 32-bit carrier")?;
        }
        let (standing, faces, next) = Self::next_scale(&before, &held, regions, realization)?;
        self.field = standing;
        if returning {
            let (faces, g) = realization.read_and_return(&self.field, regions)?;
            return Ok((faces, Some(g), Some(next)));
        }
        Ok((faces, None, Some(next)))
    }

    /// [definition; agent-inferred, November 1] **The held step read on regions it was not fit
    /// on** (the tower's acceptance 77, `TowerLearner::next_section`): the regions are read under
    /// the material before the step (`old`), and the step's size is read on them by [`scaled`]
    /// against `old`, standing where it codes them no higher. A refused step leaves the material
    /// before it, so the material that stands never codes the regions higher than `old`. At most
    /// four reads of the regions are made before the opening read.
    ///
    /// Returns the material that stands, its faces, and the read.
    #[allow(clippy::type_complexity)]
    pub(crate) fn next_scale(before: &Constitution, held: &HeldStep, regions: &[Region], realization: &mut dyn Realization) -> Result<(Constitution, Vec<Vec<Option<TowerFace>>>, Next)> {
        let before_faces = realization.read_faces(before, regions)?;
        let old = compared(&before_faces, regions)?;
        let scale = scaled(before, &held.step, held.halvings, &old, false, regions, realization)?;
        let next = Next { change: scale.change, halvings: scale.halvings, refused: scale.standing.is_none() };
        Ok(match scale.standing {
            Some((field, faces)) => (field, faces, next),
            None => (before.clone(), before_faces, next),
        })
    }

    /// One section: the step the section before deposited read on its regions (only under
    /// [`Learner::read_held`]), then its regions read and returned on the material that stands,
    /// the moments moved, and the step deposited at its size (the step fluxes, November 5; a step that
    /// moves no entry deposits nothing), priced by its prediction, transfer and external price
    /// ([`Receipt`]) and kept for the next section's transfer.
    pub fn section(&mut self, regions: &[Region]) -> Result<Receipt> {
        self.section_realized(regions, &mut Host)
    }

    /// [`Learner::section`] on a declared realization of the field's read and return; the step
    /// is deposited at its size, and the moments and the step stay on the host.
    pub fn section_realized(&mut self, regions: &[Region], realization: &mut dyn Realization) -> Result<Receipt> {
        // [the lead, November 24] The rings' skins formed from the fades the material holds now ([`Declaration::fade`]).
        self.field.refresh_fade()?;
        // [the lead, November 27] And the level's, where its rings hold their fades (`Constitution::with_level_fade`).
        if let Some(s) = self.field.scale.as_deref_mut() {
            s.coarse.refresh_fade()?;
        }
        let mut part = std::time::Instant::now();
        let mut mark = |k: usize| {
            SECTION_PARTS[k].fetch_add(part.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
            part = std::time::Instant::now();
        };
        // [realization; theory, November 13, P58 item 3] With no held step and no port the comparison reads each open site's face at its
        // class alone, so the realization is asked for those words ([`Realization::read_and_return_at_class`]); the same pairs.
        // [theory, November 13, P60 item 1d] Where the field has the opening's lift the call returns its codes beside the faces and the covector.
        let (faces_old, g, next, codes) = if self.held.is_none() && regions.iter().all(|r| r.port.is_none()) {
            let (at_class, g, codes) = realization.read_and_return_opening(&self.field, regions)?;
            mark(0);
            (compared_at_class(&at_class, regions)?, Some(g), None, codes)
        } else {
            let (faces, g, next) = self.open(regions, realization, true)?;
            let codes = if self.field.declaration.opening { regions.iter().map(|r| self.field.opening_codes(r)).collect::<Result<_>>()? } else { Vec::new() };
            mark(0);
            (compared(&faces, regions)?, g, next, codes)
        };
        let opening: Vec<(i64, usize)> = codes.iter().map(|c| (c.iter().flatten().sum(), c.iter().flatten().count())).collect();
        let mut g = g.ok_or(TowerError::Refused("a section's opening read returned no covector"))?;
        // [definition; the lead, December 2, the formal thread's G22] **The key's own gain** ([`crate::field::fovea::FoveaRows::gain`]): where it
        // stands the key's entries (the slopes over the question and the act's bias) leave the deposit, and each act the section read takes
        // its Laplace step in the passage's order from the read's own terms ([`Realization::switch_rows`]); the bias outside every act keeps
        // the deposit at the line's rate.
        let key = match (self.field.fovea.as_ref().filter(|f| !f.gain.is_empty()), self.field.fovea_at()) {
            (Some(f), Some(at)) => {
                let s0 = at + f.k.len() + f.prior.len() + f.weigh.len();
                let rows = realization.switch_rows(&self.field, regions)?;
                Some((s0..s0 + f.width + 1, rows))
            }
            _ => None,
        };
        if let Some((range, _)) = &key {
            g.resize(self.field.material_len(), 0);
            g[range.clone()].fill(0);
        }
        // [the lead, December 2, the formal thread's G26] where the kinds' key reads the question alone, its slopes over her read take no
        // covector and stand where they were founded (at zero)
        let held_read: Vec<std::ops::Range<usize>> = match (self.field.fovea.as_ref(), self.field.fovea_at()) {
            (Some(f), Some(at)) => {
                let mut held: Vec<std::ops::Range<usize>> = f.held_read_slopes().into_iter().map(|r| at + f.k.len() + f.prior.len() + r.start..at + f.k.len() + f.prior.len() + r.end).collect();
                // [the formal thread's S1] and the running sum's gain, where the switch is read at each place, stands as founded
                if f.placed {
                    let gi = at + f.k.len() + f.prior.len() + f.weigh.len() + f.switch.len() - 1;
                    held.push(gi..gi + 1);
                }
                held
            }
            _ => Vec::new(),
        };
        for r in &held_read {
            g.resize(self.field.material_len(), 0);
            g[r.clone()].fill(0);
        }
        // [definition; the lead, November 24] The level's own lane holds its other writers and the prolongation's other rows at zero: their
        // covector is none ([`Constitution::level_lane_held`]).
        if let Some(held) = self.field.level_lane_held()? {
            for i in held {
                g[i] = 0;
            }
        }
        // [definition; the lead, November 30] The symbol's word takes the fold of its tables' covector ([`crate::field::symbol_word::fold`]).
        let word = self.field.word.as_ref().map(|w| (w.periods.clone(), w.key.clone(), w.pure)).zip(self.field.word_at());
        if let Some(((periods, key, _), (base, tables))) = &word {
            g.resize(self.field.material_len(), 0);
            crate::field::symbol_word::fold(tables, periods, key.as_deref(), &mut g, *base);
        }
        let spans = spans_of(regions);
        let code_before = code_of(&faces_old, &spans);
        let final_places = crate::face::place_codes(&faces_old.pairs);
        let finals = crate::face::region_codes(&final_places, &spans);
        if faces_old.pairs.is_empty() && !faces_old.ported {
            return refuse("a section with no unresolved site");
        }
        // The sites the weighed code is a code of (§16.23): each region's domain where it reads an open site.
        let sites = spans.iter().filter(|s| s.0 > 0).map(|s| s.1 as usize).sum::<usize>()
            + regions.iter().filter_map(|r| r.port.map(|p| (p.start..p.stop.unwrap_or(r.classes.len()).min(r.classes.len())).filter(|&t| r.unresolved[t] && p.heard.is_none_or(|h| h[t])).count())).sum::<usize>();
        mark(1);
        // [the unified-theory reading of November 6, 08:54] The external price is the step the moments would deposit before this section
        // moves them, priced on this section: a step this section never shaped. [realization; the lead, November 20] The transfer, the
        // external step and its price, the covector's grains, the moments, the step and its prices are one pass a family ([`deposit_pass`]),
        // every bit as the serial passes formed them; the parts `2`, `3`, `5`, `6`, `7`, `9`, `10` and `12` of [`SECTION_PART_NAMES`] read zero.
        let rates = self.entry_rates();
        mark(4);
        let families = self.field.families_all();
        let parts = self.reading_parts();
        mark(11);
        let last = self.last.take();
        let carried = self.carried.as_mut().map(|(cf, cs)| (&mut cf[..], &mut cs[..]));
        let shapes = self.budget.map(|law| (self.field.fan_ins(), law));
        let pass = deposit_pass(&families, &g, &mut self.first, &mut self.second, &rates, self.remainder.as_deref_mut(), carried, last.as_ref(), &parts, shapes.as_ref().map(|(s, l)| (&s[..], *l)))?;
        drop(g);
        let DepositPass { mut step, transfer, external, predicted, parts: predicted_parts } = pass;
        // [the lead, December 2, the formal thread's G22] the key moves by its own gain, act by act, before the rest of the step lands
        for r in &held_read {
            step[r.clone()].fill(0);
        }
        if let Some((range, rows)) = &key {
            step[range.clone()].fill(0);
            let ln2 = crate::field::ln2_face();
            let f = self.field.fovea.as_mut().ok_or(TowerError::Refused("the key's gain on a field with no fovea"))?;
            for row in rows {
                f.gain_step(row.g, &row.question, ln2)?;
            }
        }
        // [definition; the lead, November 30] A table row moves by its own term's step and its rings' terms' steps
        // ([`crate::field::symbol_word::unfold`]); the step held for the next section's transfer keeps the word's entries at zero, since
        // their move stands in the rows' step and is priced there once.
        let word_entries = match &word {
            Some(((periods, key, pure), (base, tables))) => {
                // [the lead, November 30] A pure word's rows take no step of their own (`SymbolWord::pure`).
                if *pure {
                    for &(start, width, rows) in tables.iter() {
                        step[start..start + rows * width].fill(0);
                    }
                }
                crate::field::symbol_word::unfold(tables, periods, key.as_deref(), &mut step, *base);
                Some(*base..*base + self.field.word.as_ref().map_or(0, |w| w.rows.len()))
            }
            None => None,
        };
        mark(8);
        // [definition; Brandon, November 5 17:29 and 17:32] **The step fluxes**: it deposits at its size, and no reread of the
        // section certifies it. The reread kept a step only where the regions reread under it coded strictly fewer bits, a
        // selection on the code (a maximum in effect) that discarded what an expansion measures ("you can't discard failure
        // or mistakes, knowing what causes contraction in contrast to expansion is equally important") and cost a full read
        // of the section (27% of path75's second segment). What the step does is read by the passes the field makes anyway:
        // the next section's own covector prices it at first order ([`Receipt::transfer`]), contraction and expansion
        // alike, and the moments carry every covector.
        let (mut candidate, moved) = stepped(&self.field, &step, 0)?;
        // [definition; the lead, November 21, E5 of #1088] Under a lattice the step lands on the read part and its rest, and the read part moves
        // only where their sum crosses a lattice point ([`Learner::lattice`]).
        if moved && let Some(lattice) = self.lattice.as_mut() {
            let (families, len) = (candidate.families_all(), candidate.material_len());
            lattice.settle(&families, &mut candidate.material_mut(), len)?;
        }
        mark(13);
        if !moved {
            self.relax(&rates);
            return Ok(Receipt { sites, code_before, code_after: None, halvings: 0, deposited: false, next, predicted, change: None, transfer, external, predicted_parts, opening, finals, final_places });
        }
        self.field = candidate;
        self.relax(&rates);
        if let Some(r) = word_entries {
            step[r].fill(0);
        }
        if self.read_held {
            self.held = Some(HeldStep { step, halvings: 0 });
        } else {
            self.last = Some(HeldStep { step, halvings: 0 });
        }
        mark(14);
        Ok(Receipt { sites, code_before, code_after: None, halvings: 0, deposited: true, next, predicted, change: None, transfer, external, predicted_parts, opening, finals, final_places })
    }

    /// [definition; the lead, November 17] **The leak's relaxation** ([`Learner::leak`]): every material entry whose rate is under
    /// [`HELD_RATE`] bits moves toward rest by `release(θ, leak)`; nothing where the learner carries no leak. Each entry reads only itself,
    /// so the order is free.
    pub(crate) fn relax(&mut self, rates: &[u32]) {
        let Some(k) = self.leak else { return };
        for (slot, &rate) in self.field.material_mut().zip(rates) {
            if rate < HELD_RATE {
                *slot -= release(i128::from(*slot), k) as i32;
            }
        }
    }

    /// The learner as text: its head line (the held step's halvings, or `-`), the field, each
    /// moment on one line, then the held step on one line when one is held.
    pub fn to_text(&self) -> String {
        let join = |v: &[i128]| v.iter().map(i128::to_string).collect::<Vec<_>>().join(" ");
        let (held, step) = match &self.held {
            Some(h) => (h.halvings.to_string(), format!("{}\n", join(&h.step))),
            None => ("-".to_string(), String::new()),
        };
        {
            // [definition; theory, November 10 19:05] The founded parts' rates, a trailing line a binary without them never reads.
            // The parts the field has, in the line's order ([`written_parts`]): nineteen without carry circles, twenty-two with them, and the
            // triad's one more where the field has triads.
            let d = &self.field.declaration;
            let parts = self.rate_parts.map_or(String::new(), |rp| format!("parts {} {}\n", rp.contacts_before, written_parts(d.carry, d.triads, d.opening, d.junction, d.mark, d.loud, d.lane_leak).iter().chain(d.friction.then_some(&FRICTION_PART)).chain(d.fade.then_some(&FADE_PART)).chain(d.fade_rate.then_some(&FADE_RATE_PART)).chain(d.twin.then_some(&TWIN_PART)).map(|&p| rp.octaves[p].to_string()).collect::<Vec<_>>().join(" ")));
            // [definition; theory, November 12 00:20] Each entry's own rate, a trailing line after the parts' (`rates r₀ … r_(n−1)`).
            let own = self.own_rates.as_ref().map_or(String::new(), |r| format!("rates {}\n", r.iter().map(u32::to_string).collect::<Vec<_>>().join(" ")));
            // [definition; theory, November 12] The pass's place over a store, the text's last line and only where present ([`StorePass`]).
            let pass = self.pass.as_ref().map_or(String::new(), |p| {
                let tension = p.slice_tension.as_ref().map_or(String::new(), |t| format!("tension {}\n", t.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")));
                let clock = p.slice_clock.as_ref().map_or(String::new(), |c| format!("clock {}\n", c.iter().map(u128::to_string).collect::<Vec<_>>().join(" ")));
                let walk = p.slice_walk.as_ref().map_or(String::new(), |w| format!("walk {}\n", w.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")));
                let trail = p.slice_trail.as_ref().map_or(String::new(), |(t, l)| format!("trail {} looks {}\n", t.iter().map(i64::to_string).collect::<Vec<_>>().join(" "), l.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")));
                let joined = match (p.joined, p.joined_whole) {
                    (true, true) => "joined whole\n",
                    (true, false) => "joined\n",
                    _ => "",
                };
                let tension = format!("{tension}{clock}{walk}{trail}{joined}");
                format!("{}\n{}{tension}", p.to_line(), p.terrain.as_ref().map_or(String::new(), |t| format!("{}\n", t.to_line())))
            });
            // [definition; the lead, November 17] The store's leak, a trailing line after the rates' and only where set (`leak K`).
            let leak = self.leak.map_or(String::new(), |k| format!("leak {k}\n"));
            // [the formal thread's law of November 29 19:25 UTC] The step's budget, a trailing line after the leak's and only where set.
            let leak = match self.budget {
                Some(BudgetLaw::Moments) => format!("{leak}budget\n"),
                Some(BudgetLaw::Present) => format!("{leak}budget present\n"),
                Some(BudgetLaw::Signed) => format!("{leak}budget signed\n"),
                None => leak,
            };
            // [definition; the lead, November 18] The step's carried remainders, a trailing line after the leak's and only where carried.
            let remainder = self.remainder.as_ref().map_or(String::new(), |r| format!("remainder {}\n", r.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")));
            // [the lead, November 21, E4 of #1088] The moments' carried remainders, two trailing lines after the remainder's, only where carried.
            let carried = self.carried.as_ref().map_or(String::new(), |(cf, cs)| format!("carried_first {}\ncarried_second {}\n", cf.iter().map(i32::to_string).collect::<Vec<_>>().join(" "), cs.iter().map(i32::to_string).collect::<Vec<_>>().join(" ")));
            // [the lead, November 21, E5 of #1088] The lattice, two trailing lines after the moments' carried lines, only where set.
            let lattice = self.lattice.as_ref().map_or(String::new(), |l| format!("lattice {}\nlattice_rest {}\n", l.spread.iter().map(u64::to_string).collect::<Vec<_>>().join(" "), l.rest.iter().map(i32::to_string).collect::<Vec<_>>().join(" ")));
            // [the run-time thread, November 30] The lattice's window, one trailing line after the lattice's two, only where set: its count
            // of sections, the states joined, and one sum an entry where a state has joined.
            let window = self.lattice.as_ref().and_then(|l| l.window.as_ref()).map_or(String::new(), |w| {
                let sums = if w.mean.states() == 0 { String::new() } else { format!(" {}", w.mean.sum.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")) };
                format!("lattice_window {} {}{sums}\n", w.every, w.mean.states())
            });
            let lattice = format!("{lattice}{window}");
            format!("hnn-field-learner-v3 {} {} {} {held}\n{}{}\n{}\n{step}{parts}{own}{leak}{remainder}{carried}{lattice}{pass}", self.rate_bits, self.drawn, self.laps, self.field.to_text(), join(&self.first), join(&self.second))
        }
    }

    pub fn from_text(text: &str) -> Result<Self> {
        let mut lines = text.lines();
        let head: Vec<&str> = lines.next().unwrap_or("").split(' ').collect();
        if head.len() != 5 || head[0] != "hnn-field-learner-v3" {
            return refuse("a learner's head line that is not hnn-field-learner-v3");
        }
        let rate_bits = head[1].parse::<u32>().map_err(|_| TowerError::Refused("a learner's rate that is not a count"))?;
        let drawn = head[2].parse::<usize>().map_err(|_| TowerError::Refused("a learner's drawn keys that are not a count"))?;
        let laps = head[3].parse::<u64>().map_err(|_| TowerError::Refused("a learner's laps that are not a count"))?;
        let mut lines = lines.peekable();
        let field = Constitution::from_lines(&mut lines)?;
        let first = read_numbers::<i128>(lines.next())?;
        let second = read_numbers::<i128>(lines.next())?;
        if first.len() != field.material_len() || second.len() != field.material_len() {
            return refuse("a learner's moments that are not its field's length");
        }
        let held = match head[4] {
            "-" => None,
            h => {
                let halvings = h.parse::<u32>().map_err(|_| TowerError::Refused("a learner's held halvings that are not a count"))?;
                let step = read_numbers::<i128>(lines.next())?;
                if step.len() != field.material_len() {
                    return refuse("a learner's held step that is not its field's length");
                }
                Some(HeldStep { step, halvings })
            }
        };
        // [definition; theory, November 10 19:05] The founded parts' rates, a trailing line (`parts CONTACTS_BEFORE k₀ … k₁₄`).
        let rate_parts = match lines.peek() {
            Some(l) if l.starts_with("parts ") => {
                let v = read_numbers::<usize>(lines.next().and_then(|l| l.strip_prefix("parts ")))?;
                // The line's parts in its order ([`written_parts`]); an older line (fifteen or sixteen parts, or nineteen with carry
                // circles, or a triad field's line without the triad's octave: the line before its growth) reads its parts in order with the
                // ones it lacks at the old rate.
                // [theory, November 13, P60 item 1f] An opening field's line without the opening's octave (the line before its founding) reads with
                // it at the old rate, as a triad field's line without the triad's.
                // [theory, November 13, the junction record §7] So does a field with the return whose line lacks the junction's octave.
                // [agent-inferred, November 14, the ring record §4] So does a field that reads twice whose line lacks the mark's octave.
                // [Brandon, November 15 02:06Z] So does a field whose face reads its sites' loudness and whose line lacks the loudness's octave.
                let (carry, triads, opening, junction, mark, loud, lane_leak) = (field.declaration.carry, field.declaration.triads, field.declaration.opening, field.declaration.junction, field.declaration.mark, field.declaration.loud, field.declaration.lane_leak);
                // [the lead, November 21] A field with the friction of distance appends its part; its line without it (the line before its
                // founding) reads with it at the old rate.
                let friction = field.declaration.friction;
                let unfrictioned = written_parts(carry, triads, opening, junction, mark, loud, lane_leak);
                // [the lead, November 24] A field whose rings hold their fades appends their part; its line without it reads with it at the
                // old rate.
                let fade = field.declaration.fade;
                let unfaded: Vec<usize> = unfrictioned.iter().copied().chain(friction.then_some(FRICTION_PART)).collect();
                // [the lead, November 25] A field whose classes fade at their own rates appends their part; its line without it reads with it
                // at the old rate.
                let fade_rate = field.declaration.fade_rate;
                let unrated: Vec<usize> = unfaded.iter().copied().chain(fade.then_some(FADE_PART)).collect();
                let untwinned: Vec<usize> = unrated.iter().copied().chain(fade_rate.then_some(FADE_RATE_PART)).collect();
                // [the lead, November 25] A field whose rings hold a second fade appends its part; its line without it reads with it at the old rate.
                let twin = field.declaration.twin;
                let order: Vec<usize> = untwinned.iter().copied().chain(twin.then_some(TWIN_PART)).collect();
                let unleaked = written_parts(carry, triads, opening, junction, mark, loud, false);
                let unloud = written_parts(carry, triads, opening, junction, mark, false, false);
                let unmarked = written_parts(carry, triads, opening, junction, false, false, false);
                let unjoined = written_parts(carry, triads, opening, false, false, false, false);
                let unopened = written_parts(carry, triads, false, false, false, false, false);
                let before = written_parts(carry, 0, false, false, false, false, false);
                let older: Vec<usize> = if carry > 0 { (0..PLAIN_PARTS).chain(CIRCLE_PARTS).collect() } else { (0..PLAIN_PARTS).collect() };
                let n = v.len().saturating_sub(1);
                let slots: Vec<usize> = if n == order.len() {
                    order
                } else if twin && n == untwinned.len() {
                    untwinned
                } else if fade_rate && n == unrated.len() {
                    unrated
                } else if fade && n == unfaded.len() {
                    unfaded
                } else if friction && n == unfrictioned.len() {
                    unfrictioned
                } else if lane_leak && n == unleaked.len() {
                    unleaked
                } else if loud && n == unloud.len() {
                    unloud
                } else if mark && n == unmarked.len() {
                    unmarked
                } else if junction && n == unjoined.len() {
                    unjoined
                } else if opening && n == unopened.len() {
                    unopened
                } else if triads > 0 && n == before.len() {
                    before
                } else if n == older.len() || n == PLAIN_PARTS || n == PLAIN_PARTS - 1 {
                    older[..n].to_vec()
                } else {
                    return refuse("a learner's founded parts' rates that are not one a part");
                };
                let mut octaves = [0u32; PARTS];
                for (&slot, &k) in slots.iter().zip(&v[1..]) {
                    octaves[slot] = u32::try_from(k).map_err(|_| TowerError::Refused("a part's octaves past a count"))?;
                }
                Some(RateParts { contacts_before: v[0], octaves })
            }
            _ => None,
        };
        // [definition; theory, November 12 00:20] Each entry's own rate, a trailing line after the parts' (`rates r₀ … r_(n−1)`): one count
        // an entry, each at least one bit and under the step's carrier (the deposit shifts an `i128`, [`deposit_step`]).
        let own_rates = match lines.peek() {
            Some(l) if l.starts_with("rates ") => {
                let v = read_numbers::<u32>(lines.next().and_then(|l| l.strip_prefix("rates ")))?;
                if v.len() != field.material_len() {
                    return refuse("a learner's own rates that are not one an entry");
                }
                if v.iter().any(|&r| r == 0 || r >= i128::BITS) {
                    return refuse("an entry's own rate under one bit or past the step's carrier");
                }
                Some(v)
            }
            _ => None,
        };
        // [definition; the lead, November 17] The store's leak, a trailing line after the rates' (`leak K`): at least one bit and under the
        // material's 32-bit carrier.
        let leak = match lines.peek() {
            Some(l) if l.starts_with("leak ") => {
                let k = lines.next().and_then(|l| l.strip_prefix("leak ")).and_then(|w| w.parse::<u32>().ok()).ok_or(TowerError::Refused("a learner's leak that is not a count"))?;
                if k == 0 || k >= 32 {
                    return refuse("a leak under one bit or past the material's carrier");
                }
                Some(k)
            }
            _ => None,
        };
        // [the formal thread's law of November 29 19:25 UTC] The step's budget, a trailing `budget` line after the leak's.
        let budget = match lines.peek() {
            Some(&"budget") => Some(BudgetLaw::Moments),
            Some(&"budget present") => Some(BudgetLaw::Present),
            Some(&"budget signed") => Some(BudgetLaw::Signed),
            _ => None,
        };
        if budget.is_some() {
            lines.next();
        }
        // [definition; the lead, November 18] The step's carried remainders, a trailing line after the leak's (`remainder r₀ … r_(n−1)`):
        // one an entry, each inside one grain.
        let remainder = match lines.peek() {
            Some(l) if l.starts_with("remainder ") => {
                let v = read_numbers::<i64>(lines.next().and_then(|l| l.strip_prefix("remainder ")))?;
                if v.len() != field.material_len() {
                    return refuse("a learner's remainders that are not one an entry");
                }
                if v.iter().any(|&r| !(0..1i64 << REMAINDER_BITS).contains(&r)) {
                    return refuse("a carried remainder outside one grain");
                }
                Some(v)
            }
            _ => None,
        };
        // [definition; the lead, November 21, E4 of #1088] The moments' carried remainders, two trailing lines after the remainder's: one a
        // moment an entry, each inside half of its rate's grain.
        let carried = match lines.peek() {
            Some(l) if l.starts_with("carried_first ") => {
                let cf = read_numbers::<i32>(lines.next().and_then(|l| l.strip_prefix("carried_first ")))?;
                let cs = read_numbers::<i32>(lines.next().and_then(|l| l.strip_prefix("carried_second ")))?;
                if cf.len() != field.material_len() || cs.len() != field.material_len() {
                    return refuse("a learner's carried moments that are not one a moment an entry");
                }
                let inside = |v: &[i32], rate: u32| v.iter().all(|&r| (-(1i32 << (rate - 1))..=(1i32 << (rate - 1))).contains(&r));
                if !inside(&cf, FIRST_RATE) || !inside(&cs, SECOND_RATE) {
                    return refuse("a moment's carried remainder outside half its rate's grain");
                }
                Some((cf, cs))
            }
            _ => None,
        };
        // [definition; the lead, November 21, E5 of #1088; re-founded November 22] The lattice, two trailing lines after the moments' carried
        // lines: one spread a family, then one rest an entry, each under half its lattice's unit.
        let lattice = match lines.peek() {
            Some(l) if l.starts_with("lattice ") => {
                let spread = read_numbers::<u64>(lines.next().and_then(|l| l.strip_prefix("lattice ")))?;
                let rest = read_numbers::<i32>(lines.next().and_then(|l| l.strip_prefix("lattice_rest ")))?;
                let families = field.families_all();
                if spread.len() != families.len() || rest.len() != field.material_len() {
                    return refuse("a learner's lattice that is not one spread a family and one rest an entry");
                }
                let mut lattice = Lattice { spread, rest, window: None };
                let drops = lattice.drops(&families, field.material_len());
                if lattice.rest.iter().zip(&drops).any(|(&r, &q)| if q == 0 { r != 0 } else { i128::from(r).abs() > 1i128 << (q - 1) }) {
                    return refuse("a lattice's rest outside half its lattice's unit");
                }
                // [the run-time thread, November 30] The lattice's window, one trailing line after the lattice's two, only where set: its
                // count of sections, the states joined (fewer than the count), and one sum an entry where a state has joined.
                if lines.peek().is_some_and(|l| l.starts_with("lattice_window ")) {
                    let words = read_numbers::<i64>(lines.next().and_then(|l| l.strip_prefix("lattice_window ")))?;
                    let (Some(&every), Some(&states)) = (words.first(), words.get(1)) else { return refuse("a lattice's window without its count and its states") };
                    let sums = &words[2..];
                    let fits = if states == 0 { sums.is_empty() } else { sums.len() == field.material_len() };
                    if every < 1 || states < 0 || states >= every || !fits {
                        return refuse("a lattice's window that is not a count of sections, fewer states than it and one sum an entry");
                    }
                    let sum = if states == 0 { vec![0; field.material_len()] } else { sums.to_vec() };
                    lattice.window = Some(LatticeWindow { every: every as u64, mean: MaterialMean { sum, states } });
                }
                Some(lattice)
            }
            _ => None,
        };
        // A window's line stands once, after its lattice's two: anywhere else it would be passed over, and its law with it.
        if lines.peek().is_some_and(|l| l.starts_with("lattice_window ")) {
            return refuse("a lattice's window with no lattice before it, or a second window");
        }
        // [definition; theory, November 12] The pass's place over a store, the text's last line where present ([`StorePass`]).
        let pass = match lines.peek() {
            Some(l) if l.starts_with("pass ") => Some(StorePass::from_line(lines.next().unwrap_or(""))?),
            _ => None,
        };
        // [definition; the lead, November 21] The pass's terrain, a line after the pass line and only where set ([`PassTerrain`]).
        let pass = match (pass, lines.peek()) {
            (Some(p), Some(l)) if l.starts_with("terrain ") => Some(StorePass { terrain: Some(PassTerrain::from_line(lines.next().unwrap_or(""))?), ..p }),
            (p, _) => p,
        };
        // [definition; the lead, November 24] The slices' tensions, a line after the pass's (and its terrain's), only where set.
        let pass = match (pass, lines.peek()) {
            (Some(p), Some(l)) if l.starts_with("tension ") => {
                let t: Vec<u64> = lines.next().unwrap_or("").split_whitespace().skip(1).map(str::parse).collect::<std::result::Result<_, _>>().map_err(|_| TowerError::Refused("a tension line that is not `tension T₀ … T_(k−1)`"))?;
                if t.len() != p.slices.len() {
                    return refuse("a tension line that is not one reading a slice of the pass");
                }
                Some(StorePass { slice_tension: Some(t), ..p })
            }
            (p, _) => p,
        };
        // [definition; the lead, November 25] The slices' clocks under their tensions, a line after the tension line, only where set.
        let pass = match (pass, lines.peek()) {
            (Some(p), Some(l)) if l.starts_with("clock ") && p.slice_tension.is_some() => {
                let c: Vec<u128> = lines.next().unwrap_or("").split_whitespace().skip(1).map(str::parse).collect::<std::result::Result<_, _>>().map_err(|_| TowerError::Refused("a clock line that is not `clock C₀ … C_(k−1)`"))?;
                if c.len() != p.slices.len() {
                    return refuse("a clock line that is not one clock a slice of the pass");
                }
                Some(StorePass { slice_clock: Some(c), ..p })
            }
            (p, _) => p,
        };
        // [definition; the lead, November 25] The slices' walks, a line after the pass's (and its terrain, tension and clock lines), only where set.
        let pass = match (pass, lines.peek()) {
            (Some(p), Some(l)) if l.starts_with("walk ") => {
                let w: Vec<u64> = lines.next().unwrap_or("").split_whitespace().skip(1).map(str::parse).collect::<std::result::Result<_, _>>().map_err(|_| TowerError::Refused("a walk line that is not `walk W₀ … W_(k−1)`"))?;
                if w.len() != p.slices.len() {
                    return refuse("a walk line that is not one place a slice of the pass");
                }
                Some(StorePass { slice_walk: Some(w), ..p })
            }
            (p, _) => p,
        };
        // [definition; the lead, November 25] The slices' trails and looks, a line after the walk's, only where set.
        let pass = match (pass, lines.peek()) {
            (Some(p), Some(l)) if l.starts_with("trail ") => {
                let words: Vec<&str> = lines.next().unwrap_or("").split_whitespace().collect();
                let k = p.slices.len();
                if words.len() != 2 * k + 2 || words[k + 1] != "looks" {
                    return refuse("a trail line that is not `trail T₀ … T_(k−1) looks L₀ … L_(k−1)`");
                }
                let t: Vec<i64> = words[1..=k].iter().map(|w| w.parse()).collect::<std::result::Result<_, _>>().map_err(|_| TowerError::Refused("a trail that is not a count"))?;
                let l: Vec<u64> = words[k + 2..].iter().map(|w| w.parse()).collect::<std::result::Result<_, _>>().map_err(|_| TowerError::Refused("a look that is not a count"))?;
                Some(StorePass { slice_trail: Some((t, l)), ..p })
            }
            (p, _) => p,
        };
        // [definition; the lead, November 25] The pass reads a slice's consecutive stretches as one passage, a line after the trail's.
        let pass = match (pass, lines.peek()) {
            (Some(p), Some(&"joined")) => {
                lines.next();
                Some(StorePass { joined: true, ..p })
            }
            (Some(p), Some(&"joined whole")) => {
                lines.next();
                Some(StorePass { joined: true, joined_whole: true, ..p })
            }
            (p, _) => p,
        };
        Ok(Self { field, first, second, rate_bits, read_held: held.is_some(), drawn, laps, held, rate_parts, own_rates, leak, budget, remainder, carried, lattice, last: None, pass })
    }
}

/// [measurement; the lead, November 29 21:45 UTC, Brandon's 21:40 UTC: derive a change's mechanics before it runs] **What the chain's
/// budget does to each map's step, read from the moments alone**: for each material map of more than one column, `(start, len, cols, A,
/// B, enlarged, octaves)` where `A = Σ m² / own` and `B = Σ m² / pooled` (the step's first-order gain against its expected covector `m`,
/// under the entry's own divisor and under its chain's, each released at its family's grain), `enlarged` the entries whose pooled divisor
/// stands under their own, and `octaves` `Σ log₂ (own / pooled)` over the entries on `2^(−16)`. A reading: the state is the same with it.
/// [measurement; the run-time thread's test of November 29 22:24 UTC] **Gain and travel under the entry's own divisor and under the signed
/// budget**, from the moments alone, the first moment standing for the next section's covector: for each material map of more than one
/// column, `(start, len, cols, G_own, T_own, G_signed, T_signed, crossings)` with `G = Σ m · step` and `T = Σ step²` (each step `m /
/// divisor` on the moment's grain over `2^16`), and the entries where `E < 0` (the chain's divisor stands over the own). A divisor moves
/// heat, not drift: the law is worth a lap only where travel falls at least twice as far as gain. A reading.
pub fn signed_budget_reading(learner: &Learner) -> Vec<(usize, usize, u64, i128, i128, i128, i128, usize)> {
    let families = learner.field.families_all();
    let cols = learner.field.fan_ins();
    let mut out = Vec::new();
    for (&(start, len, grain), &c) in families.iter().zip(&cols) {
        if c <= 1 || grain != MATERIAL_BITS || len % c as usize != 0 {
            continue;
        }
        let (m, v) = (&learner.first[start..start + len], &learner.second[start..start + len]);
        let signed = budget_divisors(BudgetLaw::Signed, m, v, c as usize);
        let (mut go, mut to, mut gs, mut ts, mut crossings) = (0i128, 0i128, 0i128, 0i128, 0usize);
        for j in 0..len {
            let own = deposit_root(v[j]);
            let (so, ss) = ((m[j] << FACE_BITS) / own, (m[j] << FACE_BITS) / signed[j]);
            go += (m[j] >> FACE_BITS).saturating_mul(so);
            to += so.saturating_mul(so);
            gs += (m[j] >> FACE_BITS).saturating_mul(ss);
            ts += ss.saturating_mul(ss);
            crossings += usize::from(signed[j] > own);
        }
        out.push((start, len, c, go, to, gs, ts, crossings));
    }
    out
}

pub fn budget_reading(learner: &Learner) -> Vec<(usize, usize, u64, i128, i128, usize, i128, i128, usize)> {
    let families = learner.field.families_all();
    let cols = learner.field.fan_ins();
    let mut out = Vec::new();
    for (&(start, len, grain), &c) in families.iter().zip(&cols) {
        if c <= 1 || grain != MATERIAL_BITS || len % c as usize != 0 {
            continue;
        }
        let (m, v) = (&learner.first[start..start + len], &learner.second[start..start + len]);
        let pooled = pooled_roots(v, c as usize);
        // the present budget's divisors, the map's gain kept ([`BudgetLaw::Present`])
        let present = budget_divisors(BudgetLaw::Present, m, v, c as usize);
        let (mut a, mut b, mut enlarged, mut octaves, mut p, mut present_enlarged) = (0i128, 0i128, 0usize, 0i128, 0i128, 0usize);
        for j in 0..len {
            let own = deposit_root(v[j]);
            let pool = pooled_root(&pooled, j / c as usize, j % c as usize);
            let now = present[j];
            let m2 = m[j].saturating_mul(m[j]);
            a += m2 / own;
            b += m2 / pool;
            p += m2 / now;
            present_enlarged += usize::from(now < own);
            enlarged += usize::from(pool < own);
            octaves += crate::ratio::log2_face(((own.max(1) as u128) << UNIT_BITS) / (own.max(pool) as u128), FACE_BITS)
                - crate::ratio::log2_face(((pool.max(1) as u128) << UNIT_BITS) / (own.max(pool) as u128), FACE_BITS);
        }
        out.push((start, len, c, a, b, enlarged, octaves, p, present_enlarged));
    }
    out
}

#[cfg(test)]
mod budget_tests {
    use super::*;

    /// [the formal thread's law of November 29 19:25 UTC] On a map whose second moments are one row's activity times one column's (rank
    /// one), the chain's budget steps every entry as its own moment does, within the roots' floors; where an entry's own moment stands far
    /// under its row's and its column's, the chain's budget steps it less than its own would; and the learner's text carries the word.
    #[test]
    fn a_step_over_its_chains_budget_is_its_own_on_a_rank_one_moment_and_smaller_where_its_chain_is_loud() {
        let (rows, cols) = (3usize, 4usize);
        let families = [(0usize, rows * cols, MATERIAL_BITS)];
        let rates = vec![12u32; rows * cols];
        let parts = vec![0u8; rows * cols];
        // a first moment and a covector on 2^(−40), a second moment on its square's grain
        let grain = COVECTOR_BITS + FACE_BITS;
        let r = [1i128, 4, 9];
        let c = [1i128, 2, 3, 4];
        let open = |rank_one: bool| {
            let mut first = vec![0i128; rows * cols];
            let mut second = vec![0i128; rows * cols];
            for i in 0..rows {
                for j in 0..cols {
                    first[i * cols + j] = 1 << grain;
                    second[i * cols + j] = if rank_one || (i, j) != (2, 3) { (r[i] * c[j]) << (2 * grain) } else { 1 << (2 * grain) };
                }
            }
            (first, second)
        };
        let g = vec![1i128 << grain; rows * cols];
        for rank_one in [true, false] {
            let (mut f1, mut s1) = open(rank_one);
            let (mut f2, mut s2) = (f1.clone(), s1.clone());
            let own = deposit_pass(&families, &g, &mut f1, &mut s1, &rates, None, None, None, &parts, None).unwrap().step;
            let pooled = deposit_pass(&families, &g, &mut f2, &mut s2, &rates, None, None, None, &parts, Some((&[cols as u64], BudgetLaw::Moments))).unwrap().step;
            assert_eq!((f1.clone(), s1.clone()), (f2.clone(), s2.clone()), "the moments move as they do");
            if rank_one {
                for (a, b) in own.iter().zip(&pooled) {
                    assert!((a - b).abs() <= 1 + a.abs() / 50, "{a} against {b}");
                }
            } else {
                let k = 2 * cols + 3;
                assert!(pooled[k] < own[k], "a quiet entry on a loud chain: {} against its own {}", pooled[k], own[k]);
            }
        }
    }
}

#[cfg(test)]
mod budget_present_tests {
    use super::*;

    /// [the lead, November 29 21:50 UTC] The present budget keeps each map's expected gain at its own law's, within its integer floors, and
    /// gives an entry whose history is loud (old, conflicting laws in its second moment) the step its chain takes now: under its own law that
    /// entry steps a quarter of the others for a history sixteen times as loud, and under the present budget it steps as they do (on a
    /// coherent first moment `√(R'_i C'_j / S') = |m_ij|`, so every entry of the chain moves at one pace).
    #[test]
    fn the_present_budget_keeps_a_maps_gain_and_frees_an_entry_from_its_history() {
        let (rows, cols) = (3usize, 4usize);
        let grain = COVECTOR_BITS + FACE_BITS;
        let m = vec![1i128 << grain; rows * cols];
        let mut v = vec![1i128 << (2 * grain); rows * cols];
        v[0] <<= 4;
        let present = budget_divisors(BudgetLaw::Present, &m, &v, cols);
        let m2 = |x: i128| x.saturating_mul(x);
        let own: i128 = m.iter().zip(&v).map(|(&x, &w)| m2(x) / deposit_root(w)).sum();
        let kept: i128 = m.iter().zip(&present).map(|(&x, &d)| m2(x) / d).sum();
        assert!((kept - own).abs() <= own / 100 + (rows * cols) as i128, "{kept} against {own}");
        let own_step = |k: usize| m[k] / deposit_root(v[k]);
        assert_eq!(own_step(0) * 4, own_step(1), "under its own law the loud entry steps a quarter");
        assert_eq!(m[0] / present[0], m[1] / present[1], "under the present budget it steps with its chain");
    }
}
