//! **The one continuing listener on the octet chart**: one constitution
//! receives each section's source passages, codes and learns its target cell by cell, and releases a
//! release section's continuation cell by cell from its own released prefix until the end letter.
//! This is an exterior example boundary: the octet chart and the section framing are authored codec
//! law (`sections`), and nothing it reports is a gate.
//!
//! **The field** [agent-inferred, October 16]: MNIST's serial template, rings `[17, 7, 11]` with the
//! source on ring 0 locking all 16 classes, contacts `0 → 1 → 2`, the receiver on ring 2 at aperture
//! one, depth six and tolerance `1/16`, the pairing `c ↦ c ⊕ 1`. The template is MNIST's so that a
//! text section and an image section are read by the same parametrons; the offsets are the text's
//! own, `{1, 2}`: offset 1 joins the two nibbles of an octet and an octet's low nibble to the next
//! octet's high nibble, offset 2 joins a nibble to the same nibble of the previous octet. The
//! population is the longest section's cells (the source ports' operands are one moment's counts,
//! and one moment is one section), or the declared `--population`, at least the located `n*`.
//!
//! **One target cell** (the learning law, unchanged): with the moment holding the section's prefix,
//! `refine` opens the epoch and the commit arm reads its answer-or-hold at the combined face, before
//! `t` is revealed; `compare` against `E(t)` stages the covector of the declared comparison, and its
//! receipt's code length `−log₂ p̂(t)` under the receiver population's scored face (the wave's faces
//! combined with the tree's at the causal address, the face a release draws from) is the sealed
//! code. The wave's face alone is reported beside it as `wave`. Then `deposit` publishes; then the boundary is re-admitted when its producing port
//! changed, and `t` is ingested into the same moment. A carry-out of the joint clock closes the aeon.
//! After the section's end letter the moment is discarded, and the receiving precision event reads the
//! section's receiver features (publication needs every sample handle consumed, so its unit is the
//! section).
//!
//! **The release** (L2, not teacher-forced): a release section's source passages are ingested; each
//! cell is then the draw arm on the declared exterior key stream (`CellLaw::Draw`), beside the commit
//! arm's answer-or-hold, and the drawn class is ingested as the next cell. Nothing is compared or
//! deposited: the release teaches nothing. It stops at the end letter on an octet boundary, at a held
//! cell, or at the declared maximum.
//!
//! **The baselines** (exterior, online): KT estimators of order 0, 2 and 4 over the continuing cell
//! stream (every ingested cell counted, target cells coded before they are counted), each code the
//! exact product `Π (2N + 16)/(2n + 1)` reported as a bit enclosure with integer endpoints.

#[path = "continuing.rs"]
pub mod continuing;

use std::collections::{BTreeMap, BTreeSet};
use std::{error::Error, time::Instant};

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};

use holonics::compression::landmark::context::code_length;
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{
    Carrier, Constitution, ContinuingState, DepositReading, LinearLocus, Locus,
};
use holonics::hnn::encoding::Encoded;
use holonics::hnn::encoding::observed::PairedObservation;
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, Current, Field, FieldDeclaration, RingDeclaration,
};
use holonics::hnn::paired::{PairedCarrier, PairingDeclaration};
use holonics::hnn::port::{Deposit, Handle, MomentId, ReceiptDetail};
use holonics::hnn::ratio::Face;
use holonics::hnn::receiving::cells::{CellDecision, CellLaw};
use holonics::hnn::receiving::{COMBINED, TREE};
use holonics::hnn::reference::ExposedResident;
use holonics::hnn::{ExecutionPort, HnnError};
use holonics::ratio::algebraic::ExactInterval;
use holonics::ratio::{Rat, integer, rat};
use holonics::receiver::release::{KeyStream, ReleaseReturn};

use crate::sections::{self, CLASSES, NIBBLES, PLACES, Piece, Section};

pub const BUDGET: u64 = 1u64 << 40; // native exact-bit address budget, not a RAM/runtime limit
/// Ring 0 locks every class and carries one node more, as MNIST's template's `17 = 16 + 1` does.
const PERIODS: [u64; 3] = [CLASSES as u64 + 1, 7, 11];
const OFFSETS: [usize; 2] = [1, 2];
const EXPONENT: i64 = 2;
const DEPTH: usize = 6;
/// The bytes of one declared release key, as `mnist_observed` reads them.
const RELEASE_KEY_BYTES: usize = 32;
const KT_ORDERS: [usize; 3] = [0, 2, 4];
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[allow(
    clippy::disallowed_methods,
    reason = "the framed sections and the key file are read only by this exterior example boundary"
)]
fn read(path: &str) -> Result<Vec<u8>> {
    Ok(std::fs::read(path)?)
}

#[allow(
    clippy::disallowed_methods,
    reason = "full resident checkpoints are exterior example I/O"
)]
fn write_checkpoint(path: &str, bytes: &[u8]) -> Result<Vec<u8>> {
    if let Some(parent) = std::path::Path::new(path).parent() {
        std::fs::create_dir_all(parent)?;
    }
    let temporary = format!("{path}.tmp");
    std::fs::write(&temporary, bytes)?;
    let staged = std::fs::read(&temporary)?;
    if staged != bytes {
        return Err(
            format!("staged checkpoint {temporary:?} differed after write/read-back").into(),
        );
    }
    std::fs::rename(&temporary, path)?;
    let committed = std::fs::read(path)?;
    if committed != bytes {
        return Err(format!("committed checkpoint {path:?} differed after atomic rename").into());
    }
    Ok(committed)
}

fn checkpoint_path(directory: &str, completed: usize) -> String {
    format!(
        "{}/step-{completed:06}.state",
        directory.trim_end_matches('/')
    )
}

fn checkpoint_counts(value: &str) -> Result<Vec<usize>> {
    let mut counts = value
        .split(',')
        .map(str::parse::<usize>)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    counts.sort_unstable();
    counts.dedup();
    if counts.is_empty() || counts.contains(&0) {
        return Err("--checkpoint-every requires positive comma-separated section counts".into());
    }
    Ok(counts)
}

fn save_checkpoint<R: ExposedResident>(
    resident: &R,
    opening: &Constitution,
    source: usize,
    directory: &str,
    completed: usize,
) -> Result<()> {
    let state = resident.continuing_state(source)?;
    if state.passage().is_none() {
        return Err("checkpoint lacks the resident passage required for resume/evaluation".into());
    }
    let path = checkpoint_path(directory, completed);
    let text = state.to_text();
    let read_back = write_checkpoint(&path, text.as_bytes())?;
    if read_back != text.as_bytes() {
        return Err(format!("checkpoint {path:?} differed after write/read-back").into());
    }
    let read_back_text = std::str::from_utf8(&read_back)?;
    let parsed = ContinuingState::from_text(read_back_text)?;
    if parsed != state {
        return Err(
            format!("checkpoint {path:?} did not parse to its exact resident state").into(),
        );
    }
    let restored = opening.clone().continued(&parsed)?;
    if &restored != resident.constitution() {
        return Err(
            format!("checkpoint {path:?} does not restore the resident constitution").into(),
        );
    }
    println!(
        "checkpoint completed_sections={completed} kind=full_resident path={path:?} source_ring={source} bytes={} byte_roundtrip_equal=true state_parse_equal=true constitution_equal=true passage_included=true",
        read_back.len(),
    );
    Ok(())
}

#[allow(
    clippy::disallowed_methods,
    reason = "full resident checkpoints are exterior example I/O"
)]
fn save_latest_checkpoint<R: ExposedResident>(
    resident: &R,
    opening: &Constitution,
    source: usize,
    path: &str,
    completed: usize,
) -> Result<()> {
    let state = resident.continuing_state(source)?;
    if state.passage().is_none() {
        return Err("checkpoint lacks the resident passage required for resume/evaluation".into());
    }
    let text = state.to_text();
    let read_back = write_checkpoint(path, text.as_bytes())?;
    if read_back != text.as_bytes() {
        return Err(format!("latest checkpoint {path:?} differed after write/read-back").into());
    }
    let parsed = ContinuingState::from_text(std::str::from_utf8(&read_back)?)?;
    if parsed != state || opening.clone().continued(&parsed)? != *resident.constitution() {
        return Err(
            format!("latest checkpoint {path:?} failed state/constitution round-trip").into(),
        );
    }
    println!(
        "checkpoint_latest completed_sections={completed} kind=full_resident path={path:?} source_ring={source} bytes={} byte_roundtrip_equal=true state_parse_equal=true constitution_equal=true passage_included=true",
        read_back.len(),
    );
    Ok(())
}

fn field(population: u64) -> Result<Field> {
    let mut declared = FieldDeclaration::campaign_one(population);
    let axis = ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero());
    declared.rings = PERIODS
        .iter()
        .enumerate()
        .map(|(g, &period)| RingDeclaration {
            period,
            screw: axis.clone(),
            placements: (0..period)
                .map(|n| FieldDeclaration::quarter_turn(n, period))
                .collect(),
            lock: if g == 0 {
                (0..CLASSES as u64).collect()
            } else {
                Vec::new()
            },
            reflector: (0..period)
                .map(|p| ((period - p) % period) as usize)
                .collect(),
            admittance: integer(2),
            initial: 0,
        })
        .collect();
    declared.contacts = [(0, 1), (1, 2)]
        .iter()
        .map(|&(from, to)| ContactDeclaration {
            from,
            to,
            channel: (0..PERIODS[from].min(PERIODS[to]) as usize)
                .map(|node| (node, node))
                .collect(),
            admittance: integer(2),
            exponent: integer(EXPONENT),
        })
        .collect();
    declared.sources = vec![0];
    declared.loops.clear();
    declared.alphabet = CLASSES;
    declared.offsets = OFFSETS.to_vec();
    declared.receivers[0].ring = 2;
    declared.receivers[0].aperture = 1;
    declared.receivers[0].depth = DEPTH;
    declared.receivers[0].tolerance = rat(1, CLASSES as i64);
    declared.lattice.clear();
    Ok(Field::declare(declared.by_lattice_rule())?)
}

/// An exact sum of code-length enclosures, reported with integer endpoints `[⌊Σ lower⌋, ⌈Σ upper⌉]`.
#[derive(Clone, Debug)]
struct CodeSum {
    lower: Rat,
    upper: Rat,
    cells: u64,
}

impl Default for CodeSum {
    fn default() -> Self {
        Self {
            lower: integer(0),
            upper: integer(0),
            cells: 0,
        }
    }
}

impl CodeSum {
    fn add(&mut self, interval: &ExactInterval) {
        self.lower += &interval.lower;
        self.upper += &interval.upper;
        self.cells += 1;
    }

    fn merge(&mut self, other: &CodeSum) {
        self.lower += &other.lower;
        self.upper += &other.upper;
        self.cells += other.cells;
    }

    fn bits(&self) -> String {
        format!(
            "[{},{}]",
            self.lower.floor().to_integer(),
            self.upper.ceil().to_integer()
        )
    }
}

/// An online order-`k` KT code over the continuing nibble stream (a cell's class read as its nibble,
/// whatever place the chart bears): the exact product of the coded cells' inverse probabilities,
/// `Π (2N + 16)/(2n + 1)`.
#[derive(Clone)]
struct Kt {
    order: usize,
    counts: BTreeMap<(usize, u64), [u64; NIBBLES]>,
    numerator: BigUint,
    denominator: BigUint,
}

impl Kt {
    fn new(order: usize) -> Self {
        Self {
            order,
            counts: BTreeMap::new(),
            numerator: BigUint::one(),
            denominator: BigUint::one(),
        }
    }

    fn context(&self, history: &[usize]) -> (usize, u64) {
        let seen = history.len().min(self.order);
        let packed = history[history.len() - seen..]
            .iter()
            .fold(0u64, |key, &class| (key << 4) | (class % NIBBLES) as u64);
        (seen, packed)
    }

    /// The cell's probability `(2n + 1)/(2N + 16)` at its context, before it is counted.
    fn code(&mut self, history: &[usize], class: usize) -> (u64, u64) {
        let counts = self
            .counts
            .get(&self.context(history))
            .copied()
            .unwrap_or([0; NIBBLES]);
        let n = 2 * counts[class % NIBBLES] + 1;
        let total = 2 * counts.iter().sum::<u64>() + NIBBLES as u64;
        self.numerator *= n;
        self.denominator *= total;
        (n, total)
    }

    fn count(&mut self, history: &[usize], class: usize) {
        let context = self.context(history);
        self.counts.entry(context).or_insert([0; NIBBLES])[class % NIBBLES] += 1;
    }

    /// `log₂(D/N)` enclosed by bit lengths: `[ℓ(D) − ℓ(N) − 1, ℓ(D) − ℓ(N) + 1]`.
    fn bits(&self) -> String {
        let difference = self.denominator.bits() as i128 - self.numerator.bits() as i128;
        format!("[{},{}]", difference - 1, difference + 1)
    }
}

/// The exterior cell stream the baselines read: its last cells, enough for the largest order.
#[derive(Clone)]
struct Stream {
    recent: Vec<usize>,
    baselines: Vec<Kt>,
}

impl Stream {
    fn new() -> Self {
        Self {
            recent: Vec::new(),
            baselines: KT_ORDERS.iter().map(|&order| Kt::new(order)).collect(),
        }
    }

    fn code(&mut self, class: usize) -> Vec<(u64, u64)> {
        let recent = &self.recent;
        self.baselines
            .iter_mut()
            .map(|kt| kt.code(recent, class))
            .collect()
    }

    fn count(&mut self, class: usize) {
        for kt in &mut self.baselines {
            kt.count(&self.recent, class);
        }
        self.advance(class);
    }

    /// Moves the context past a cell without counting it.
    fn advance(&mut self, class: usize) {
        self.recent.push(class);
        let keep = KT_ORDERS.iter().copied().max().unwrap_or(0);
        if self.recent.len() > keep {
            self.recent.remove(0);
        }
    }

    /// The baselines frozen at their counts, as the read freezes the constitution: each code
    /// restarts at one, and a frozen read codes and advances without counting.
    fn frozen(&self) -> Self {
        let mut frozen = self.clone();
        for kt in &mut frozen.baselines {
            kt.numerator = BigUint::one();
            kt.denominator = BigUint::one();
        }
        frozen
    }

    fn bits(&self) -> String {
        self.baselines
            .iter()
            .map(|kt| format!("kt{}={}", kt.order, kt.bits()))
            .collect::<Vec<_>>()
            .join(" ")
    }
}

/// Elapsed nanoseconds by kind, summed exactly.
#[derive(Clone, Default)]
struct Cost {
    refine: u128,
    compare: u128,
    deposit: u128,
    ingest: u128,
    close_aeon: u128,
    admission: u128,
    admissions: u64,
    close_aeons: u64,
    precision: u128,
    release_cells: u128,
}

impl Cost {
    fn merge(&mut self, other: &Cost) {
        self.refine += other.refine;
        self.compare += other.compare;
        self.deposit += other.deposit;
        self.ingest += other.ingest;
        self.close_aeon += other.close_aeon;
        self.admission += other.admission;
        self.admissions += other.admissions;
        self.close_aeons += other.close_aeons;
        self.precision += other.precision;
        self.release_cells += other.release_cells;
    }

    fn line(&self) -> String {
        format!(
            "refine_ns={} compare_ns={} deposit_ns={} ingest_ns={} close_aeon_ns={} close_aeons={} admission_ns={} admissions={} precision_ns={} release_cells_ns={}",
            self.refine,
            self.compare,
            self.deposit,
            self.ingest,
            self.close_aeon,
            self.close_aeons,
            self.admission,
            self.admissions,
            self.precision,
            self.release_cells,
        )
    }
}

fn elapsed(started: Instant) -> u128 {
    started.elapsed().as_nanos()
}

/// The released residuals of the contact factors over the run, per entry, bounded above: each
/// `|e|` is rounded up to a dyadic with eight significant bits, so each entry's sum is a certified
/// upper bound on its `|Σe|` and stays a short dyadic. Read against half the locus's founding
/// unit, the bound of Lean `HNN/LatticeDeposit/Rebase.history_release_lt`. Empty while the
/// factors keep their exact remainder and release nothing.
#[derive(Default)]
struct FactorReleases {
    sums: BTreeMap<(Locus, Carrier, usize), Rat>,
    founding: BTreeMap<Locus, u32>,
}

impl FactorReleases {
    fn add(&mut self, reading: &DepositReading, constitution: &Constitution) -> Result<()> {
        for (locus, carrier, entry, released) in &reading.released {
            if !matches!(carrier, Carrier::Factor(_) | Carrier::FactorScale(_))
                || released.is_zero()
            {
                continue;
            }
            if !self.founding.contains_key(locus) {
                self.founding
                    .insert(*locus, constitution.lattice(*locus)?.exponent());
            }
            let (numerator, denominator) = (released.numer().abs(), released.denom().clone());
            let shift = (denominator.bits() as i64 - numerator.bits() as i64 + 8).max(0) as usize;
            let scaled: BigInt = numerator << shift;
            let ceiling = (&scaled + &denominator - BigInt::one()) / &denominator;
            *self
                .sums
                .entry((*locus, *carrier, *entry))
                .or_insert_with(Rat::zero) += Rat::new(ceiling, BigInt::one() << shift);
        }
        Ok(())
    }

    /// Per locus: the entries that released, the largest bound, and its ordering against half the
    /// founding unit `2^(−L₀−1)`.
    fn line(&self) -> String {
        let mut by_locus: BTreeMap<Locus, (usize, Rat)> = BTreeMap::new();
        for ((locus, _, _), sum) in &self.sums {
            let (count, largest) = by_locus.entry(*locus).or_insert((0, Rat::zero()));
            *count += 1;
            if sum > largest {
                *largest = sum.clone();
            }
        }
        let parts: Vec<String> = by_locus
            .iter()
            .map(|(locus, (count, largest))| {
                let exponent = self.founding[locus] + 1;
                let half = Rat::new(BigInt::one(), BigInt::one() << exponent as usize);
                let ordering = if largest < &half { "lt" } else { "ge" };
                format!("{locus:?}:entries={count},largest<={largest},half_founding_unit=2^-{exponent},{ordering}")
            })
            .collect();
        format!("[{}]", parts.join(";"))
    }
}

/// The families one deposit stepped, each as `locus/family:k` with its certified exponent `k` (the
/// step is `2^k`), a family whose entries took no lattice coordinate marked `~` (its move retained
/// below the lattice).
fn stepped_families(reading: &DepositReading) -> String {
    let out: Vec<String> = reading
        .steps
        .iter()
        .map(|(locus, step)| {
            let kept = if reading.vanished.contains(&(*locus, step.family)) {
                "~"
            } else {
                ""
            };
            format!("{locus:?}/{:?}:{}{kept}", step.family, step.step.exponent)
        })
        .collect();
    format!("[{}]", out.join(","))
}

/// `⌊log₂ x⌋` of a positive rational, the exponent `e` of its dyadic enclosure `2^e ≤ x < 2^(e+1)`;
/// zero is written `z`.
fn dyadic(x: &Rat) -> String {
    if x.is_zero() {
        return "z".into();
    }
    let (p, r) = (x.numer().magnitude(), x.denom().magnitude());
    let k = p.bits() as i64 - r.bits() as i64;
    let at_least = if k >= 0 {
        *p >= (r << k as usize)
    } else {
        (p << (-k) as usize) >= *r
    };
    let e = if at_least { k } else { k - 1 };
    if x.is_negative() {
        format!("negative({e})")
    } else {
        e.to_string()
    }
}

/// Published-ray dyadic context only. Equality with a bound does not reconstruct
/// selection history or rule out earlier joint cuts. Exact terms are printed separately.
fn step_certificates(reading: &DepositReading) -> String {
    let out: Vec<String> = reading
        .steps
        .iter()
        .map(|(locus, read)| {
            let step = &read.step;
            let own = |bound: &Rat| {
                if bound.is_zero() {
                    "-".to_string()
                } else {
                    dyadic(&(Rat::one() / bound))
                }
            };
            let curvature_bound = if step.curvature.is_zero() {
                "-".to_string()
            } else {
                dyadic(&(&step.alignment / &step.curvature))
            };
            format!(
                "{locus:?}/{:?}:{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
                read.family,
                step.exponent,
                curvature_bound,
                own(&step.covector),
                dyadic(&step.alignment),
                dyadic(&step.curvature),
                dyadic(&step.covector),
                dyadic(&read.gain),
                dyadic(&read.moves),
                dyadic(&read.bound),
                dyadic(&read.readout),
                dyadic(&read.amplitude),
            )
        })
        .collect();
    format!("[{}]", out.join(","))
}

/// Exact certificate observation, without changing or re-certifying the returned step.
/// `eta_bound` is an upper bound on displacement, never a realized displacement.
fn exact_certificate(
    locus: Locus,
    read: &holonics::hnn::constitution::StepReading,
    vanished: bool,
) -> String {
    let step = &read.step;
    format!(
        "locus={locus:?} family={:?} k={} eta={} a={} C={} c={} kappa2={} b={} m={} readout2={} amplitude={} eta_bound={} vanished={vanished}",
        read.family,
        step.exponent,
        step.step,
        step.alignment,
        step.curvature,
        step.covector,
        read.gain,
        read.moves,
        read.bound,
        read.readout,
        read.amplitude,
        &step.step * &read.bound,
    )
}

/// Frozen comparison predecessor, used only by the opt-in diagnostic trace. Never read
/// the live post-ingest moment as the compared operand or reconstruct a delta from eta.
struct PairTrace {
    ring: usize,
    offset: usize,
    pair: holonics::hnn::moment::PairPort,
    table: Option<holonics::hnn::moment::OffsetTable>,
    remainders: Vec<(Locus, Carrier, usize, Rat)>,
}

fn pair_trace_before(
    field: &Field,
    constitution: &Constitution,
    moment: &holonics::hnn::moment::SourceMoment,
    deposit: &Deposit,
    section: usize,
    cell: usize,
) -> Result<Vec<PairTrace>> {
    use holonics::hnn::constitution::FactorGradient;
    let mut traces = Vec::new();
    for step in deposit.factors() {
        let FactorGradient::PairPort {
            ring,
            offset,
            outputs,
            current,
            earlier,
        } = step.gradient()
        else {
            continue;
        };
        let table = moment.offset_table(field, *ring, *offset)?;
        let (mut e2, mut e1) = (Rat::zero(), Rat::zero());
        if let Some(table) = &table {
            for c in 0..field.ring(*ring).placements().len() {
                let mut one = Rat::zero();
                for (_, value) in table.normalized(c, field.alphabet()) {
                    e2 += &value * &value;
                    one += value.abs();
                }
                e1 += &one * &one;
            }
        }
        if e2 != step.energy || step.pair_operand_norm().is_some_and(|norm| norm != &e1) {
            return Err("pair trace differs from the frozen comparison operand".into());
        }
        let gradient2: Vec<Rat> = [outputs, current, earlier]
            .iter()
            .map(|rows| rows.iter().flatten().map(|x| x * x).sum())
            .collect();
        println!(
            "pair_operand section={section} j={cell} ring={ring} offset={offset} source_cells={} commit={} e2={e2} e1={e1} witnessed={} gradient_e2={} gradient_a2={} gradient_b2={}",
            moment.cells(),
            deposit.commit(),
            step.pair_operand_norm().is_some(),
            gradient2[0],
            gradient2[1],
            gradient2[2]
        );
        traces.push(PairTrace {
            ring: *ring,
            offset: *offset,
            pair: constitution
                .pair_port(*ring, *offset)
                .ok_or("missing pair trace predecessor")?
                .clone(),
            table,
            remainders: constitution
                .carried_remainders()
                .into_iter()
                .filter(|(l, c, _, _)| {
                    *l == Locus::SourcePort(*ring)
                        && matches!(c, Carrier::Pair { offset: declared, .. } if declared == offset)
                })
                .collect(),
        });
    }
    Ok(traces)
}

fn pair_trace_after(
    field: &Field,
    after: &Constitution,
    traces: &[PairTrace],
    section: usize,
    cell: usize,
) -> Result<()> {
    let remainders = after.carried_remainders();
    for trace in traces {
        let ring = trace.ring;
        let offset = trace.offset;
        let locus = Locus::SourcePort(ring);
        let new = after
            .pair_port(ring, offset)
            .ok_or("missing pair trace successor")?;
        let unit = after.lattice(locus)?.unit();
        let old_families = [
            trace.pair.outputs(),
            trace.pair.current_reads(),
            trace.pair.earlier_reads(),
        ];
        let new_families = [new.outputs(), new.current_reads(), new.earlier_reads()];
        for family in 0..3 {
            let mut max_delta = Rat::zero();
            let mut max_entry = 0;
            let mut changed = 0;
            for (entry, (old, new)) in old_families[family]
                .iter()
                .flatten()
                .zip(new_families[family].iter().flatten())
                .enumerate()
            {
                let delta = (new - old).abs();
                if !delta.is_zero() {
                    changed += 1;
                }
                if delta > max_delta {
                    max_delta = delta;
                    max_entry = entry;
                }
            }
            let carrier = Carrier::Pair { offset, family };
            let max_remainder = |rs: &[(Locus, Carrier, usize, Rat)]| {
                rs.iter()
                    .filter(|(l, c, _, _)| *l == locus && *c == carrier)
                    .map(|(_, _, _, x)| x.abs())
                    .max()
                    .unwrap_or_else(Rat::zero)
            };
            let before_remainder = max_remainder(&trace.remainders);
            let after_remainder = max_remainder(&remainders);
            println!(
                "pair_applied section={section} j={cell} ring={ring} offset={offset} family={family} changed={changed} max_entry={max_entry} max_delta={max_delta} unit={unit} delta_units={} predecessor_remainder={before_remainder} successor_remainder={after_remainder} remainder_units={}",
                &max_delta / &unit,
                &after_remainder / &unit
            );
        }
        let (mut output2, mut output_max) = (Rat::zero(), Rat::zero());
        if let Some(table) = &trace.table {
            for phase in 0..field.ring(ring).placements().len() {
                let old = trace.pair.apply_table(
                    table,
                    phase,
                    field.alphabet(),
                    field.ring(ring).width(),
                );
                let next =
                    new.apply_table(table, phase, field.alphabet(), field.ring(ring).width());
                for (old, next) in old.iter().zip(next) {
                    let delta = next - old;
                    output2 += &delta * &delta;
                    output_max = output_max.max(delta.abs());
                }
            }
        }
        println!(
            "pair_output_applied section={section} j={cell} ring={ring} offset={offset} frozen_operand_output2={output2} max_output_delta={output_max}"
        );
    }
    Ok(())
}

/// The exact receiving operands of one staged deposit: each linear sample's feature, nothing else.
fn receiving_features(deposit: &Deposit, ring: usize) -> Vec<Vec<Rat>> {
    deposit
        .linear()
        .iter()
        .filter(|step| step.locus == LinearLocus::Receiving(ring))
        .flat_map(|step| step.samples.iter().map(|sample| sample.feature.clone()))
        .collect()
}

/// The listener's boundary at the current material: kept while its producing port is unchanged,
/// re-admitted when a deposit changed it.
struct Boundary {
    pairing: PairingDeclaration,
    observation: PairedObservation,
}

impl Boundary {
    fn current(&mut self, field: &Field, material: &Constitution, cost: &mut Cost) -> Result<()> {
        if self.observation.check_material(material).is_err() {
            let started = Instant::now();
            self.observation = PairedObservation::admit(field, material, &self.pairing)?;
            cost.admission += elapsed(started);
            cost.admissions += 1;
        }
        Ok(())
    }
}

/// Ingest a passage into the moment (opened when `None`), closing the aeon at every carry-out.
fn ingest<P: ExecutionPort>(
    port: &P,
    resident: &mut P::Resident,
    moment: Option<MomentId>,
    encoded: &Encoded,
    cost: &mut Cost,
) -> Result<MomentId>
where
    P::Resident: ExposedResident,
{
    let mut at = 0;
    let mut moment = moment;
    while at < encoded.len() {
        let part = encoded.part(at..encoded.len())?;
        let started = Instant::now();
        let (id, receipt) = port.ingest(resident, moment.as_ref(), &part)?;
        cost.ingest += elapsed(started);
        let consumed = receipt
            .forward
            .into_present()
            .ok_or("ingest returned no receipt")?;
        if consumed.cells == 0 {
            return Err("ingestion made no progress".into());
        }
        at += consumed.cells;
        moment = Some(id);
        if consumed.carry_out {
            let admitted = resident.admitted().to_vec();
            let started = Instant::now();
            let closed = port.close_aeon(resident, &admitted)?;
            cost.close_aeon += elapsed(started);
            cost.close_aeons += 1;
            if let Some(boundary) = closed.forward.present() {
                println!(
                    "aeon cells={} released={:?} constitution_bits=[{},{}] state_bits=[{},{}]",
                    boundary.cells,
                    boundary.collapse.released,
                    boundary.collapse.bits[0],
                    boundary.collapse.bits[1],
                    boundary.state_bits[0],
                    boundary.state_bits[1],
                );
            }
        }
    }
    moment.ok_or_else(|| "an empty passage opened no moment".into())
}

/// The compare's code lengths at its target: the receiver population's scored face (the wave's faces
/// combined with the tree's at the causal address), the face the release draws from, and beside it
/// the tree's executed face alone (the population's first family).
fn scored_code(detail: &ReceiptDetail) -> Result<(ExactInterval, Option<ExactInterval>)> {
    match detail {
        ReceiptDetail::Compare {
            code_length, tree, ..
        } => Ok((code_length.clone(), tree.first().cloned())),
        _ => Err("a compare returned no compare receipt".into()),
    }
}

/// An exact code-length enclosure with integer endpoints `[⌊lower⌋, ⌈upper⌉]`.
fn enclosure(interval: &ExactInterval) -> String {
    format!(
        "[{},{}]",
        interval.lower.floor().to_integer(),
        interval.upper.ceil().to_integer()
    )
}

/// Accumulated likelihood codes since the population opening, excluding prior costs.
/// A positive combined-minus-tree gap means the combined family's likelihood trails.
/// No posterior-weight claim is made: priors, charging, and unresolved intervals remain distinct.
fn population_line(constitution: &Constitution, ring: usize) -> String {
    let Some(population) = constitution.population(ring) else {
        return "population_tree=unavailable population_combined=unavailable population_gap=unavailable".to_owned();
    };
    let tree = population.family_code(TREE).ok().flatten();
    let combined = population.family_code(COMBINED).ok().flatten();
    let display = |value: &Option<ExactInterval>| {
        value
            .as_ref()
            .map_or_else(|| "unavailable".to_owned(), enclosure)
    };
    let gap = match (&tree, &combined) {
        (Some(tree), Some(combined)) => enclosure(&ExactInterval {
            lower: &combined.lower - &tree.upper,
            upper: &combined.upper - &tree.lower,
        }),
        _ => "unavailable".to_owned(),
    };
    format!(
        "population_tree={} population_combined={} population_gap={gap}",
        display(&tree),
        display(&combined)
    )
}

/// The wave face's exact spread over the classes: the number of distinct grain cells
/// `(carry, phase)` and the number of distinct fibres. A face's mass reads only its grain cell
/// (`p̂_c = 2^(n_c − n_top) θ^(k_c) / Z`, `hnn::ratio::Face`), so the face is exactly uniform iff the
/// first count is 1: Face validates 0 <= phase < grain, making carry + phase/grain injective.
/// Distinct fibres under one grain cell are motion that stays below the grain.
fn face_spread(face: &Face) -> (usize, usize) {
    let cells: BTreeSet<(&BigInt, u64)> = face
        .cells()
        .iter()
        .map(|cell| (&cell.carry, cell.phase))
        .collect();
    let fibres: BTreeSet<&Rat> = face.cells().iter().map(|cell| &cell.fibre).collect();
    (cells.len(), fibres.len())
}

/// The count of exactly uniform wave faces over a run of cells, and of those whose fibres differ.
#[derive(Default)]
struct Flatness {
    faces: u64,
    flat: u64,
    flat_fibred: u64,
}

impl Flatness {
    fn add(&mut self, (cells, fibres): (usize, usize)) {
        self.faces += 1;
        if cells == 1 {
            self.flat += 1;
            if fibres > 1 {
                self.flat_fibred += 1;
            }
        }
    }

    fn line(&self) -> String {
        format!(
            "wave_flat_faces={}/{} wave_flat_fibred={}",
            self.flat, self.faces, self.flat_fibred
        )
    }
}

/// The current deposit receipt's prior exponent reading, `from->to`, with its held reason.
/// This reports the active law's receipt; it does not infer monotonicity or recompute an old prior rule.
fn prior_move(reading: &DepositReading) -> String {
    reading
        .charts
        .iter()
        .filter(|(locus, _)| matches!(locus, Locus::ReceivingMap(_)))
        .filter_map(|(_, chart)| chart.prior.as_ref())
        .map(|moved| match &moved.held {
            Some(held) => format!("{}->{}/{held:?}", moved.from, moved.to),
            None => format!("{}->{}", moved.from, moved.to),
        })
        .collect::<Vec<_>>()
        .join(",")
}

/// The kind of the target octet a cell belongs to, read on the exterior octet chart: an observer's
/// split of the read, never a law. The cells past the target's octets are its end letter.
fn octet_kind(target: &[u8], j: usize) -> &'static str {
    match target.get(j / PLACES) {
        None => "end",
        Some(b'0'..=b'9') => "digit",
        Some(b'a'..=b'z' | b'A'..=b'Z') => "letter",
        Some(b' ') => "space",
        Some(b'\n') => "newline",
        Some(b'<' | b'>') => "angle",
        Some(b'=') => "equals",
        Some(b'#') => "hash",
        Some(_) => "other",
    }
}

/// The drawn class's own code under the scored face it was drawn from, `−log₂ p(c)` enclosed by
/// the face's mass enclosure: the release's surprise, comparable with a reference's teacher-forced
/// code per cell.
fn drawn_code(cell: &CellDecision, class: usize) -> Result<ExactInterval> {
    let mass = cell
        .face
        .get(class)
        .ok_or("the draw's face has no mass for its class")?;
    if !mass.lower.is_positive() {
        return Err("the drawn class's mass enclosure reaches zero".into());
    }
    Ok(ExactInterval {
        lower: code_length(&mass.upper)?.lower,
        upper: code_length(&mass.lower)?.upper,
    })
}

/// Missing diagnostic enclosures never stop the listener or masquerade as zero code.
#[derive(Default)]
struct DiagnosticCode {
    code: CodeSum,
    missing: u64,
}

impl DiagnosticCode {
    fn add(&mut self, interval: Option<&ExactInterval>) {
        match interval {
            Some(value) => self.code.add(value),
            None => self.missing += 1,
        }
    }
    fn merge(&mut self, other: &Self) {
        self.code.merge(&other.code);
        self.missing += other.missing;
    }
    fn bits(&self) -> String {
        if self.missing == 0 {
            self.code.bits()
        } else {
            format!("unavailable(missing={})", self.missing)
        }
    }
}

/// One kind's read: its cells' sealed and tree codes and the commit arm's outcomes against the
/// target (a certified single class equal to it, a certified single class other than it, a hold).
#[derive(Default)]
struct KindRead {
    sealed: CodeSum,
    tree: DiagnosticCode,
    right: u64,
    wrong: u64,
    hold: u64,
}

#[cfg(test)]
mod diagnostic_tests {
    use super::*;

    #[test]
    fn certificate_exact_fields_and_observation_are_preserved() {
        use holonics::hnn::constitution::{Family, StepReading};
        use holonics::holon::deposition::CertifiedStep;
        let read = StepReading {
            family: Family::Pair(1),
            step: CertifiedStep {
                exponent: -3,
                step: rat(1, 8),
                alignment: rat(2, 3),
                curvature: rat(5, 7),
                covector: rat(11, 13),
            },
            gain: rat(17, 19),
            moves: rat(23, 29),
            bound: rat(31, 37),
            readout: rat(41, 43),
            amplitude: rat(47, 53),
        };
        let before = read.clone();
        let line = exact_certificate(Locus::SourcePort(0), &read, true);
        assert_eq!(
            line,
            "locus=SourcePort(0) family=Pair(1) k=-3 eta=1/8 a=2/3 C=5/7 c=11/13 kappa2=17/19 b=23/29 m=31/37 readout2=41/43 amplitude=47/53 eta_bound=31/296 vanished=true"
        );
        assert_eq!(read, before);
    }

    #[test]
    fn diagnostic_prefix_options_require_an_isolated_bounded_snapshot() {
        let args = |cap: &str, output: &str| {
            [
                "--learn",
                "input",
                "--learn-from",
                "4",
                "--learn-count",
                "5",
                "--checkpoint-in",
                "input-state",
                "--population",
                "23803",
                "--diagnostic-target-cells",
                cap,
                "--diagnostic-state",
                output,
            ]
            .map(str::to_owned)
        };
        assert!(options(&args("2", "nonexistent-diagnostic-fixture.state")).is_ok());
        assert!(options(&args("0", "nonexistent-diagnostic-fixture.state")).is_err());
        assert!(options(&args("5", "nonexistent-diagnostic-fixture.state")).is_err());
        assert!(options(&args("2", "input-state")).is_err());
        assert!(options(&args("2", "Cargo.toml")).is_err());
    }

    #[test]
    fn certificate_exponents_keep_zero_and_boundaries_explicit() {
        assert_eq!(dyadic(&integer(0)), "z");
        assert_eq!(dyadic(&integer(1)), "0");
        assert_eq!(dyadic(&rat(1, 8)), "-3");
        assert_eq!(dyadic(&rat(7, 8)), "-1");
        assert_eq!(dyadic(&rat(9, 8)), "0");
        assert_eq!(dyadic(&rat(-1, 8)), "negative(-3)");
    }

    #[test]
    fn face_spread_distinguishes_normalized_cells_and_fibres() {
        use holonics::hnn::receiving::ReceivingRead;
        fn face(values: &[Rat]) -> Face {
            let logits = values
                .iter()
                .flat_map(|x| [x.clone(), integer(0)])
                .collect();
            Face::of_read(&ReceivingRead::of_logits(logits, 4), 4).unwrap()
        }
        assert_eq!(face_spread(&face(&[integer(0)])), (1, 1));
        let f = face(&[rat(1, 16), rat(1, 8)]);
        assert_eq!(face_spread(&f), (1, 2));
        assert_eq!(f.mass(0).unwrap(), f.mass(1).unwrap());
        assert_eq!(face_spread(&face(&[integer(0), rat(1, 4)])), (2, 1));
        assert_eq!(face_spread(&face(&[integer(0), integer(1)])), (2, 1));
        let mut counts = Flatness::default();
        counts.add((1, 1));
        counts.add((1, 2));
        counts.add((2, 1));
        assert_eq!(counts.line(), "wave_flat_faces=2/3 wave_flat_fibred=1");
    }

    #[test]
    fn diagnostic_code_keeps_unavailable_distinct_from_zero() {
        let mut code = DiagnosticCode::default();
        code.add(Some(&ExactInterval::point(integer(2))));
        assert_eq!(code.bits(), "[2,2]");
        code.add(None);
        assert_eq!(code.bits(), "unavailable(missing=1)");
        let mut total = DiagnosticCode::default();
        total.merge(&code);
        assert_eq!(total.bits(), code.bits());
    }

    #[test]
    fn drawn_surprise_uses_the_scored_mass_without_mutating_the_decision() {
        let mut cell = CellDecision {
            phase: 0,
            release: ReleaseReturn::Hold,
            classes: vec![0],
            key: None,
            bits: 4,
            face: vec![ExactInterval::point(rat(1, 4))],
        };
        let before = cell.clone();
        let code = drawn_code(&cell, 0).unwrap();
        assert!(code.lower <= integer(2) && code.upper >= integer(2));
        assert_eq!(cell, before);
        cell.face[0].lower = integer(0);
        let mut code = DiagnosticCode::default();
        code.add(drawn_code(&cell, 0).ok().as_ref());
        assert_eq!(code.bits(), "unavailable(missing=1)");
        assert!(drawn_code(&cell, 1).is_err());
    }

    #[test]
    fn exterior_kind_counts_both_nibbles_and_the_end_separately() {
        let target = b"A1 \n<=>#?";
        for (i, kind) in [
            "letter", "digit", "space", "newline", "angle", "equals", "angle", "hash", "other",
        ]
        .iter()
        .enumerate()
        {
            for place in 0..PLACES {
                assert_eq!(octet_kind(target, i * PLACES + place), *kind);
            }
        }
        assert_eq!(octet_kind(target, target.len() * PLACES), "end");
        assert_eq!(octet_kind(target, target.len() * PLACES + 1), "end");
    }
}

/// The commit arm's answer-or-hold at the receiver's combined face, read before the target.
fn committed_classes<P: ExecutionPort>(
    port: &P,
    resident: &mut P::Resident,
    pending: &holonics::hnn::port::PendingId,
    cost: &mut Cost,
) -> Result<(String, Vec<usize>, bool)>
where
    P::Resident: ExposedResident,
{
    let started = Instant::now();
    let committed = port
        .release_cells(resident, pending, CellLaw::Commit)?
        .forward
        .into_present()
        .ok_or("the commit returned no cells")?;
    cost.release_cells += elapsed(started);
    let cell = committed
        .cells
        .first()
        .ok_or("the commit decided no cell")?;
    Ok((
        arm(cell),
        cell.classes.clone(),
        matches!(cell.release, ReleaseReturn::Released { .. }),
    ))
}

fn arm(cell: &CellDecision) -> String {
    match &cell.release {
        ReleaseReturn::Released { .. } => format!("released{:?}", cell.classes),
        ReleaseReturn::Drawn(draw) => format!(
            "drawn(class={},key={},cell=[{},{}))",
            draw.class,
            cell.key
                .as_ref()
                .map_or("none".into(), |(index, _)| index.to_string()),
            draw.prior_upper,
            draw.through_lower,
        ),
        ReleaseReturn::Hold => format!("hold{:?}", cell.classes),
        ReleaseReturn::Unresolved(_) => format!("unresolved{:?}", cell.classes),
        ReleaseReturn::NoContinuationBridges { .. } => "no_key".into(),
        other => format!("{other:?}"),
    }
}

/// Octets as text, every octet that is not printable ASCII or a line end escaped as `\xNN`.
/// The released pieces as text: printable octets as themselves, other octets as `\xNN`, and a
/// slipped cell as `⟨place nibble⟩` (`⟨H7⟩`, `⟨L7⟩`), so no released cell is hidden.
fn shown(pieces: &[Piece]) -> String {
    let mut text = String::new();
    for piece in pieces {
        match *piece {
            Piece::Octet(b'\n') => text.push('\n'),
            Piece::Octet(octet @ 0x20..=0x7e) => text.push(char::from(octet)),
            Piece::Octet(octet) => text.push_str(&format!("\\x{octet:02x}")),
            Piece::End => text.push_str("⟨end⟩"),
            Piece::Slip(class) => {
                let place = if class < NIBBLES { 'H' } else { 'L' };
                text.push_str(&format!("⟨{place}{:x}⟩", class % NIBBLES));
            }
        }
    }
    text
}

struct Options {
    arrival_context: bool,
    learn: Option<String>,
    learn_count: Option<usize>,
    release: Option<String>,
    release_count: Option<usize>,
    read: Option<String>,
    read_count: Option<usize>,
    read_from: usize,
    keys: Option<String>,
    population: Option<u64>,
    max_release_octets: usize,
    checkpoint_dir: Option<String>,
    checkpoint_every: Vec<usize>,
    checkpoint_in: Option<String>,
    learn_from: usize,
    checkpoint_latest: Option<String>,
    wall_seconds: Option<u64>,
    certificate_trace: bool,
    diagnostic_target_cells: Option<usize>,
    diagnostic_state: Option<String>,
}

fn options(args: &[String]) -> Result<Options> {
    let mut options = Options {
        arrival_context: false,
        learn: None,
        learn_count: None,
        release: None,
        release_count: None,
        read: None,
        read_count: None,
        read_from: 0,
        keys: None,
        population: None,
        // [agent-inferred, October 16] The longest solution of the GSM8K learning partition, in
        // octets: a release longer than every target it learned from is held by declaration.
        max_release_octets: 1_228,
        checkpoint_dir: None,
        checkpoint_every: Vec::new(),
        checkpoint_in: None,
        learn_from: 0,
        checkpoint_latest: None,
        wall_seconds: None,
        certificate_trace: false,
        diagnostic_target_cells: None,
        diagnostic_state: None,
    };
    let mut at = 0;
    while at < args.len() {
        if args[at] == "--certificate-trace" {
            options.certificate_trace = true;
            at += 1;
            continue;
        }
        if args[at] == "--arrival-context" {
            options.arrival_context = true;
            at += 1;
            continue;
        }
        let value = args
            .get(at + 1)
            .ok_or_else(|| format!("{} needs a value", args[at]))?
            .clone();
        match args[at].as_str() {
            "--learn" => options.learn = Some(value),
            "--learn-count" => options.learn_count = Some(value.parse()?),
            "--release" => options.release = Some(value),
            "--release-count" => options.release_count = Some(value.parse()?),
            "--read" => options.read = Some(value),
            "--read-count" => options.read_count = Some(value.parse()?),
            "--read-from" => options.read_from = value.parse()?,
            "--keys" => options.keys = Some(value),
            "--population" => options.population = Some(value.parse()?),
            "--max-release-octets" => options.max_release_octets = value.parse()?,
            "--checkpoint-dir" => options.checkpoint_dir = Some(value),
            "--checkpoint-every" => options.checkpoint_every = checkpoint_counts(&value)?,
            "--checkpoint-in" => options.checkpoint_in = Some(value),
            "--learn-from" => options.learn_from = value.parse()?,
            "--checkpoint-latest" => options.checkpoint_latest = Some(value),
            "--wall-seconds" => options.wall_seconds = Some(value.parse()?),
            "--diagnostic-target-cells" => options.diagnostic_target_cells = Some(value.parse()?),
            "--diagnostic-state" => options.diagnostic_state = Some(value),
            other => return Err(format!("unknown argument {other}").into()),
        }
        at += 2;
    }
    if options.diagnostic_target_cells.is_some() || options.diagnostic_state.is_some() {
        if !matches!(options.diagnostic_target_cells, Some(1..=4))
            || options.diagnostic_state.is_none()
            || options.learn.is_none()
            || options.checkpoint_in.is_none()
            || options.checkpoint_dir.is_some()
            || options.checkpoint_latest.is_some()
            || options.read.is_some()
            || options.release.is_some()
        {
            return Err("diagnostic prefix requires 1..=4 cells, a separate --diagnostic-state, --learn and --checkpoint-in, with no ordinary checkpoint/read/release outputs".into());
        }
        if options.diagnostic_state == options.checkpoint_in {
            return Err("diagnostic state must not overwrite its input checkpoint".into());
        }
        if std::path::Path::new(options.diagnostic_state.as_ref().unwrap()).exists() {
            return Err("diagnostic state destination already exists".into());
        }
    }
    if options.read.is_some() && options.release.is_some() {
        return Err(
            "teacher-forced read and question-only release require separate processes".into(),
        );
    }
    if !options.checkpoint_every.is_empty() && options.checkpoint_dir.is_none() {
        return Err("--checkpoint-every requires --checkpoint-dir".into());
    }
    if options.wall_seconds == Some(0) {
        return Err("--wall-seconds must be positive".into());
    }
    if options.wall_seconds.is_some() && options.checkpoint_latest.is_none() {
        return Err("--wall-seconds requires --checkpoint-latest for safe boundary resume".into());
    }
    if options.checkpoint_latest.is_some() && options.learn.is_none() {
        return Err("--checkpoint-latest requires a learning frame".into());
    }
    if options.learn_from > 0 && options.checkpoint_in.is_none() {
        return Err("--learn-from requires --checkpoint-in".into());
    }
    if options.checkpoint_in.is_some() && options.learn.is_some() && options.learn_from == 0 {
        return Err(
            "resuming a learning frame with --checkpoint-in requires --learn-from N".into(),
        );
    }
    if options.checkpoint_in.is_some() && options.population.is_none() {
        return Err(
            "--checkpoint-in requires --population from the original field declaration".into(),
        );
    }
    Ok(options)
}

#[cfg(test)]
mod boundary_tests {
    #[test]
    fn arrival_context_is_explicit_and_compatible_with_paired_observation() {
        use super::*;
        use holonics::hnn::constitution::ReceivingLayout;
        assert!(!options(&[]).unwrap().arrival_context);
        assert!(
            options(&["--arrival-context".to_owned()])
                .unwrap()
                .arrival_context
        );
        let population = holonics::hnn::moment::capacity_located(&PERIODS, &[0], CLASSES, &OFFSETS)
            .unwrap()
            .n_star();
        let field = field(u64::try_from(population).unwrap()).unwrap();
        let pairing = PairingDeclaration::Family {
            table: (0..CLASSES).map(|c| (c, c ^ 1)).collect(),
        };
        let mut material = PairedCarrier::found(
            &field,
            Constitution::initial(&field, BUDGET).unwrap(),
            0,
            &pairing,
        )
        .unwrap()
        .0;
        for receiver in field.receivers() {
            assert_eq!(
                material.receiving_layout(receiver.ring),
                Some(ReceivingLayout::Single)
            );
            material
                .bind_arrival_context_receiving(receiver.ring)
                .unwrap();
            assert!(matches!(
                material.receiving_layout(receiver.ring),
                Some(ReceivingLayout::ArrivalContext { .. })
            ));
        }
        PairedObservation::admit(&field, &material, &pairing).unwrap();
    }

    #[test]
    fn teacher_forced_read_and_question_only_release_cannot_share_a_process() {
        let args = [
            "--read",
            "development_read.hlsn",
            "--release",
            "development_release.hlsn",
        ]
        .map(str::to_owned);
        assert!(super::options(&args).is_err());
        assert!(super::options(&args[..2]).is_ok());
        assert!(super::options(&args[2..]).is_ok());
    }

    #[test]
    fn full_resident_checkpoint_options_are_explicit_and_ordered() {
        let args = [
            "--checkpoint-dir",
            "checkpoints",
            "--checkpoint-every",
            "64,16,64",
        ]
        .map(str::to_owned);
        let parsed = super::options(&args).unwrap();
        assert_eq!(parsed.checkpoint_every, [16, 64]);

        let invalid = ["--checkpoint-in", "state"].map(str::to_owned);
        assert!(super::options(&invalid).is_err());
        let resumable = [
            "--checkpoint-in",
            "state",
            "--population",
            "80",
            "--learn",
            "learn.hlsn",
            "--learn-from",
            "16",
        ]
        .map(str::to_owned);
        assert_eq!(super::options(&resumable).unwrap().learn_from, 16);
        let bounded = [
            "--learn",
            "learn.hlsn",
            "--checkpoint-latest",
            "latest.state",
            "--wall-seconds",
            "3600",
        ]
        .map(str::to_owned);
        let parsed = super::options(&bounded).unwrap();
        assert_eq!(parsed.wall_seconds, Some(3600));
        assert_eq!(parsed.checkpoint_latest.as_deref(), Some("latest.state"));
        assert!(super::options(&["--wall-seconds", "0"].map(str::to_owned)).is_err());
        assert!(super::options(&["--wall-seconds", "60"].map(str::to_owned)).is_err());
    }
}

fn sections_of(path: Option<&String>, count: Option<usize>) -> Result<Vec<Section>> {
    let Some(path) = path else {
        return Ok(Vec::new());
    };
    let mut sections = sections::read_frames(&read(path)?)?;
    if let Some(count) = count {
        sections.truncate(count);
    }
    Ok(sections)
}

pub fn run<P, Mount, Restore>(
    port: &P,
    args: &[String],
    mount_with: Mount,
    mount_continued: Restore,
) -> Result<()>
where
    P: ExecutionPort,
    P::Resident: ExposedResident,
    Mount: Fn(&Field, &Current, Constitution) -> std::result::Result<P::Resident, HnnError>,
    Restore: Fn(
        &Field,
        &Current,
        Constitution,
        &ContinuingState,
    ) -> std::result::Result<P::Resident, HnnError>,
{
    let options = options(args)?;
    // Keep the whole learning frame for a stable field population across resumed suffix chunks.
    // `--learn-count` is the global exclusive end index; `--learn-from` is the global start.
    let learn = sections_of(options.learn.as_ref(), None)?;
    let learn_end = options.learn_count.unwrap_or(learn.len());
    let release = sections_of(options.release.as_ref(), options.release_count)?;
    if release.iter().any(|section| !section.target.is_empty()) {
        return Err("question-only release sections must have empty targets".into());
    }
    let reads = sections_of(
        options.read.as_ref(),
        options.read_count.map(|count| count + options.read_from),
    )?
    .into_iter()
    .skip(options.read_from)
    .collect::<Vec<_>>();
    let mut keys = match &options.keys {
        Some(path) => Some(KeyStream::new(read(path)?, RELEASE_KEY_BYTES)?),
        None => None,
    };
    if !release.is_empty() && keys.is_none() {
        return Err("a release needs --keys, the declared exterior key stream".into());
    }
    let mut longest = 0usize;
    for (index, section) in learn.iter().chain(&release).chain(&reads).enumerate() {
        let cells = section.source_cells(index)?.len() + section.target_cells(index)?.len();
        longest = longest.max(cells);
    }
    let located =
        holonics::hnn::moment::capacity_located(&PERIODS, &[0], CLASSES, &OFFSETS)?.n_star();
    if learn_end > learn.len() {
        return Err(format!(
            "--learn-count {learn_end} exceeds the available {} learning sections",
            learn.len()
        )
        .into());
    }
    if options.learn_from > learn_end {
        return Err(format!(
            "--learn-from {} is after the requested training endpoint {learn_end}",
            options.learn_from,
        )
        .into());
    }
    if options
        .checkpoint_every
        .iter()
        .any(|&count| count <= options.learn_from || count > learn_end)
    {
        return Err(format!(
            "checkpoint counts must lie in the current global training interval ({}, {learn_end}]",
            options.learn_from,
        )
        .into());
    }
    let population = options
        .population
        .unwrap_or(longest as u64)
        .max(u64::try_from(located).map_err(|_| "the located capacity does not fit u64")?);
    let field = field(population)?;
    let pairing = PairingDeclaration::Family {
        table: (0..CLASSES).map(|c| (c, c ^ 1)).collect(),
    };
    let mut material =
        PairedCarrier::found(&field, Constitution::initial(&field, BUDGET)?, 0, &pairing)?.0;
    if options.arrival_context {
        for receiver in field.receivers() {
            material.bind_arrival_context_receiving(receiver.ring)?;
        }
    }
    for receiver in field.receivers() {
        println!(
            "receiving_configuration ring={} layout={:?} arrival_context={} finite_candidate_admission={}",
            receiver.ring,
            material.receiving_layout(receiver.ring),
            options.arrival_context,
            options.arrival_context,
        );
    }
    let observation = PairedObservation::admit(&field, &material, &pairing)?;
    let mut boundary = Boundary {
        pairing,
        observation,
    };
    let mut resident = if let Some(path) = &options.checkpoint_in {
        let text = String::from_utf8(read(path)?)?;
        let state = ContinuingState::from_text(&text)?;
        if state.ring() != 0 || state.passage().is_none() {
            return Err("--checkpoint-in requires a full source-0 resident continuation".into());
        }
        let restored = material.clone().continued(&state)?;
        let resident =
            mount_continued(&field, &Current::at_rest(&field), material.clone(), &state)?;
        if resident.constitution() != &restored {
            return Err("continued mount did not reproduce the saved constitution".into());
        }
        println!(
            "checkpoint_input path={path:?} bytes={} kind=full_resident passage_included=true mount_continued=true learned_sections_before_resume={}",
            text.len(),
            options.learn_from,
        );
        resident
    } else {
        mount_with(&field, &Current::at_rest(&field), material.clone())?
    };
    println!(
        "listener chart=octet_nibbles places={PLACES} classes={CLASSES} end_letter={:?} rings={PERIODS:?} offsets={OFFSETS:?} exponent={EXPONENT} depth={DEPTH} sources=[0] receiver_ring=2 aperture=1 tolerance=1/{CLASSES} pairing=c^1 population={population} longest_section_cells={longest} located_n_star={located} learn_sections={} release_sections={} keys={} max_release_octets={}",
        sections::end_cells(),
        learn_end,
        release.len(),
        options.keys.as_deref().unwrap_or("none"),
        options.max_release_octets,
    );
    let mut stream = Stream::new();
    let mut factor_releases = FactorReleases::default();
    let mut run_code = CodeSum::default();
    let mut run_tree = DiagnosticCode::default();
    let mut run_cost = Cost::default();
    let run_started = Instant::now();
    let mut completed_sections = options.learn_from;
    let mut stop_reason = "requested_end";
    for index in options.learn_from..learn_end {
        let section = &learn[index];
        let started = Instant::now();
        let mut cost = Cost::default();
        let mut code = CodeSum::default();
        let baseline_before: Vec<(BigUint, BigUint)> = stream
            .baselines
            .iter()
            .map(|kt| (kt.numerator.clone(), kt.denominator.clone()))
            .collect();
        let source = section.source_cells(index)?;
        let target = section.target_cells(index)?;
        if target.is_empty() {
            return Err(format!("learning section {index} has no target").into());
        }
        if options
            .diagnostic_target_cells
            .is_some_and(|cap| target.len() < cap)
        {
            return Err("diagnostic cap must fit entirely in its first section".into());
        }
        boundary.current(&field, resident.constitution(), &mut cost)?;
        let encoded = boundary.observation.encode(&source)?;
        let mut moment = ingest(port, &mut resident, None, &encoded, &mut cost)?;
        for &class in &source {
            stream.count(class);
        }
        let mut features = Vec::new();
        let mut maximal_runs: BTreeMap<Vec<usize>, u64> = BTreeMap::new();
        let mut wave = CodeSum::default();
        let mut tree_code = DiagnosticCode::default();
        let mut flatness = Flatness::default();
        for (j, &class) in target.iter().enumerate() {
            let cell_started = Instant::now();
            let phases = resident
                .admitted()
                .first()
                .ok_or("no admitted receiver")?
                .clone();
            let refine_started = Instant::now();
            let (pending, refined) = port.refine(&mut resident, &moment, &phases)?;
            let refine_ns = elapsed(refine_started);
            cost.refine += refine_ns;
            let faces = refined
                .forward
                .present()
                .ok_or("refinement returned no face")?;
            let [face] = faces.faces.as_slice() else {
                return Err(
                    format!("expected one receiving phase, got {}", faces.faces.len()).into(),
                );
            };
            if face.cells().len() != CLASSES {
                return Err(
                    format!("expected {CLASSES} class cells, got {}", face.cells().len()).into(),
                );
            }
            let wave_code = face.code_length(class)?;
            wave.add(&wave_code);
            let (wave_cells, wave_fibres) = face_spread(face);
            flatness.add((wave_cells, wave_fibres));
            let (committed, maximal, _) =
                committed_classes(port, &mut resident, &pending, &mut cost)?;
            *maximal_runs.entry(maximal.clone()).or_default() += 1;
            let kt = stream.code(class);
            let target_cell = boundary.observation.encode(&[class])?;
            let compare_started = Instant::now();
            let (staged, compared) = port.compare(&mut resident, pending, &target_cell)?;
            let compare_ns = elapsed(compare_started);
            cost.compare += compare_ns;
            let (sealed, tree) = scored_code(&compared.receipt.detail)?;
            code.add(&sealed);
            tree_code.add(tree.as_ref());
            features.extend(
                compared
                    .deposit
                    .present()
                    .map(|deposit| receiving_features(deposit, phases.ring()))
                    .ok_or("compare returned no staged deposit")?,
            );
            let pair_traces = if options.certificate_trace {
                pair_trace_before(
                    &field,
                    resident.constitution(),
                    resident.moment(&moment).ok_or("missing compared moment")?,
                    compared
                        .deposit
                        .present()
                        .ok_or("missing compared deposit")?,
                    index,
                    j,
                )?
            } else {
                Vec::new()
            };
            let deposit_started = Instant::now();
            let deposited = port.deposit(&mut resident, staged)?;
            let deposit_ns = elapsed(deposit_started);
            let stepped = deposited
                .deposit
                .present()
                .map(stepped_families)
                .unwrap_or_default();
            let prior = deposited
                .deposit
                .present()
                .map(prior_move)
                .unwrap_or_default();
            if let Some(reading) = deposited.deposit.present() {
                factor_releases.add(reading, resident.constitution())?;
                if options.certificate_trace {
                    pair_trace_after(&field, resident.constitution(), &pair_traces, index, j)?;
                    if let ReceiptDetail::Deposit { reread, .. } = &deposited.receipt.detail {
                        println!(
                            "reread_exact section={index} j={j} lower={} upper={} native_deposit_accepted=true",
                            reread.lower, reread.upper
                        );
                    }
                    println!("cert section={index} j={j} {}", step_certificates(reading));
                    for (locus, read) in &reading.steps {
                        println!(
                            "cert_exact section={index} j={j} {}",
                            exact_certificate(
                                *locus,
                                read,
                                reading.vanished.contains(&(*locus, read.family))
                            )
                        );
                    }
                }
            }
            cost.deposit += deposit_ns;
            boundary.current(&field, resident.constitution(), &mut cost)?;
            let next = boundary.observation.encode(&[class])?;
            moment = ingest(port, &mut resident, Some(moment), &next, &mut cost)?;
            stream.count(class);
            println!(
                "cell section={index} j={j} class={class} sealed=[{},{}] tree={} wave=[{},{}] commit={committed} kt0={}/{} kt2={}/{} kt4={}/{} refine_ns={refine_ns} compare_ns={compare_ns} deposit_ns={deposit_ns} cell_ns={} steps={stepped} prior={prior} wave_cells={wave_cells} wave_fibres={wave_fibres}",
                sealed.lower,
                sealed.upper,
                tree.as_ref()
                    .map_or_else(|| "unavailable".to_owned(), enclosure),
                wave_code.lower,
                wave_code.upper,
                kt[0].0,
                kt[0].1,
                kt[1].0,
                kt[1].1,
                kt[2].0,
                kt[2].1,
                elapsed(cell_started),
            );
            if options
                .diagnostic_target_cells
                .is_some_and(|cap| j + 1 == cap)
            {
                // Observe exactly after the ordinary ingest, before section-end precision.
                // This full native state includes its open moment; it is a diagnostic
                // partial-section snapshot, not a completed-section listener checkpoint.
                let state = resident.continuing_state(0)?;
                let text = state.to_text();
                let path = options.diagnostic_state.as_ref().unwrap();
                let bytes = write_checkpoint(path, text.as_bytes())?;
                let parsed = ContinuingState::from_text(std::str::from_utf8(&bytes)?)?;
                if bytes != text.as_bytes() || parsed != state {
                    return Err("diagnostic full-state round trip failed".into());
                }
                println!(
                    "diagnostic_prefix section={index} target_cells={} completed_section=false section_precision_applied=false full_native_state=true ordinary_section_resume=false bytes={}",
                    j + 1,
                    bytes.len()
                );
                return Ok(());
            }
        }
        port.discard(&mut resident, Handle::Moment(moment))?;
        let precision_started = Instant::now();
        let phases = resident
            .admitted()
            .first()
            .ok_or("no admitted receiver for the precision event")?
            .clone();
        let precision = resident.constitution().receiving_precision_event(
            phases.ring(),
            &features,
            phases.tolerance(),
        )?;
        let precision_applied = match precision {
            Some(event) => match resident.publish_receiving_precision(&event) {
                Ok(()) => "applied".to_string(),
                Err(HnnError::ConstitutionBudget { bits, budget, .. }) => {
                    format!("refused_budget(bits={bits},budget={budget})")
                }
                Err(error) => return Err(error.into()),
            },
            None => "none".to_string(),
        };
        cost.precision += elapsed(precision_started);
        let section_baselines = stream
            .baselines
            .iter()
            .zip(&baseline_before)
            .map(|(kt, (numerator, denominator))| {
                let n = &kt.numerator / numerator;
                let d = &kt.denominator / denominator;
                let difference = d.bits() as i128 - n.bits() as i128;
                format!("kt{}=[{},{}]", kt.order, difference - 1, difference + 1)
            })
            .collect::<Vec<_>>()
            .join(" ");
        let by_locus = resident
            .constitution()
            .carrier_bits_by_locus()
            .into_iter()
            .filter(|(_, parts)| parts.total() > 0)
            .map(|(locus, parts)| {
                format!(
                    "{locus:?}:{}+{}+{}",
                    parts.entries, parts.remainders, parts.solved
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        println!(
            "section index={index} source_cells={} target_cells={} sealed_bits={} tree_bits={} wave_bits={} {} {} {section_baselines} committed_classes={maximal_runs:?} precision_event={precision_applied} commit={} exact_constitution_bits={} bits_by_locus=[{by_locus}] factor_release={} resident_state_bits={} elapsed_ms={} {}",
            source.len(),
            target.len(),
            code.bits(),
            tree_code.bits(),
            wave.bits(),
            flatness.line(),
            population_line(resident.constitution(), phases.ring()),
            resident.constitution().commit(),
            resident.constitution().exact_bits(),
            factor_releases.line(),
            resident.state_bits(),
            elapsed(started) / 1_000_000,
            cost.line(),
        );
        if options.checkpoint_every.binary_search(&(index + 1)).is_ok() {
            let directory = options
                .checkpoint_dir
                .as_deref()
                .ok_or("checkpoint directory disappeared after option validation")?;
            save_checkpoint(
                &resident,
                &material,
                field.sources()[0],
                directory,
                index + 1,
            )?;
        }
        run_code.merge(&code);
        run_tree.merge(&tree_code);
        run_cost.merge(&cost);
        completed_sections = index + 1;
        if let Some(path) = options.checkpoint_latest.as_deref() {
            save_latest_checkpoint(
                &resident,
                &material,
                field.sources()[0],
                path,
                completed_sections,
            )?;
        }
        if options
            .wall_seconds
            .is_some_and(|seconds| run_started.elapsed().as_secs() >= seconds)
        {
            stop_reason = "wall_budget_boundary";
            break;
        }
    }
    println!(
        "train_progress completed_sections={completed_sections} requested_end={learn_end} total_sections={} stop_reason={stop_reason} elapsed_wall_ns={}",
        learn.len(),
        elapsed(run_started),
    );
    if options.learn_from < learn_end {
        let cells = u128::from(run_code.cells.max(1));
        let learning = run_cost.refine + run_cost.compare + run_cost.deposit;
        println!(
            "learned sections={} target_cells={} sealed_bits={} tree_bits={} {} {} learning_ns_per_target_cell={} rem {} wall_ns={} {}",
            completed_sections - options.learn_from,
            run_code.cells,
            run_code.bits(),
            run_tree.bits(),
            resident.admitted().first().map_or_else(
                || "population=unavailable".to_owned(),
                |phase| population_line(resident.constitution(), phase.ring())
            ),
            stream.bits(),
            learning / cells,
            learning % cells,
            elapsed(run_started),
            run_cost.line(),
        );
    }
    // Teacher-forced read: compare stages the target only to read its receipt, then the staged
    // deposit is discarded. No target deposit is applied; the passage still ingests each target.
    // The diagnostics observe those existing receipts and add no native operation.
    for (index, section) in reads.iter().enumerate() {
        let started = Instant::now();
        let mut cost = Cost::default();
        let mut code = CodeSum::default();
        let mut phase_bits = [CodeSum::default(), CodeSum::default()];
        let source = section.source_cells(index)?;
        let target = section.target_cells(index)?;
        boundary.current(&field, resident.constitution(), &mut cost)?;
        let encoded = boundary.observation.encode(&source)?;
        let mut moment = ingest(port, &mut resident, None, &encoded, &mut cost)?;
        let mut frozen = stream.frozen();
        for &class in &source {
            frozen.advance(class);
        }
        let mut single_hits = 0u64;
        let mut wave = CodeSum::default();
        let mut tree_code = DiagnosticCode::default();
        let mut flatness = Flatness::default();
        let mut kinds: BTreeMap<&'static str, KindRead> = BTreeMap::new();
        for (j, &class) in target.iter().enumerate() {
            let phases = resident
                .admitted()
                .first()
                .ok_or("no admitted receiver")?
                .clone();
            let refine_started = Instant::now();
            let (pending, refined) = port.refine(&mut resident, &moment, &phases)?;
            cost.refine += elapsed(refine_started);
            let faces = refined
                .forward
                .present()
                .ok_or("refinement returned no face")?;
            let [face] = faces.faces.as_slice() else {
                return Err(
                    format!("expected one receiving phase, got {}", faces.faces.len()).into(),
                );
            };
            let wave_code = face.code_length(class)?;
            wave.add(&wave_code);
            let (wave_cells, wave_fibres) = face_spread(face);
            flatness.add((wave_cells, wave_fibres));
            let (committed, maximal, certified) =
                committed_classes(port, &mut resident, &pending, &mut cost)?;
            let kind = octet_kind(&section.target, j);
            let read = kinds.entry(kind).or_default();
            match (certified, maximal.as_slice()) {
                (true, [single]) if *single == class => read.right += 1,
                (true, _) => read.wrong += 1,
                (false, _) => read.hold += 1,
            }
            if maximal == [class] {
                single_hits += 1;
            }
            let target_cell = boundary.observation.encode(&[class])?;
            let compare_started = Instant::now();
            let (staged, compared) = port.compare(&mut resident, pending, &target_cell)?;
            cost.compare += elapsed(compare_started);
            let (sealed, tree) = scored_code(&compared.receipt.detail)?;
            code.add(&sealed);
            tree_code.add(tree.as_ref());
            phase_bits[j % 2].add(&sealed);
            let read = kinds.entry(kind).or_default();
            read.sealed.add(&sealed);
            read.tree.add(tree.as_ref());
            println!(
                "read_cell section={index} j={j} class={class} kind={kind} sealed=[{},{}] tree={} wave=[{},{}] commit={committed} wave_cells={wave_cells} wave_fibres={wave_fibres}",
                sealed.lower,
                sealed.upper,
                tree.as_ref()
                    .map_or_else(|| "unavailable".to_owned(), enclosure),
                wave_code.lower,
                wave_code.upper,
            );
            frozen.code(class);
            frozen.advance(class);
            port.discard(&mut resident, Handle::Staged(staged))?;
            let next = boundary.observation.encode(&[class])?;
            moment = ingest(port, &mut resident, Some(moment), &next, &mut cost)?;
        }
        port.discard(&mut resident, Handle::Moment(moment))?;
        println!(
            "read section={index} source_cells={} target_cells={} sealed_bits={} tree_bits={} wave_bits={} {} frozen_{} high_nibble_bits={} low_nibble_bits={} single_committed_hits={single_hits} elapsed_ms={} {}",
            source.len(),
            target.len(),
            code.bits(),
            tree_code.bits(),
            wave.bits(),
            flatness.line(),
            frozen.bits().replace(" kt", " frozen_kt"),
            phase_bits[0].bits(),
            phase_bits[1].bits(),
            elapsed(started) / 1_000_000,
            cost.line(),
        );
        for (kind, read) in &kinds {
            println!(
                "read_kind section={index} kind={kind} cells={} sealed_bits={} tree_bits={} certified_right={} certified_wrong={} hold={}",
                read.sealed.cells,
                read.sealed.bits(),
                read.tree.bits(),
                read.right,
                read.wrong,
                read.hold,
            );
        }
    }
    for (index, section) in release.iter().enumerate() {
        let started = Instant::now();
        let mut cost = Cost::default();
        let keys = keys.as_mut().ok_or("a release needs keys")?;
        let source = section.source_cells(index)?;
        boundary.current(&field, resident.constitution(), &mut cost)?;
        let encoded = boundary.observation.encode(&source)?;
        let mut moment = ingest(port, &mut resident, None, &encoded, &mut cost)?;
        let mut released: Vec<usize> = Vec::new();
        let mut release_code = DiagnosticCode::default();
        let mut stop = "maximum";
        while released.len() < 2 * options.max_release_octets {
            let phases = resident
                .admitted()
                .first()
                .ok_or("no admitted receiver")?
                .clone();
            let refine_started = Instant::now();
            let (pending, _) = port.refine(&mut resident, &moment, &phases)?;
            cost.refine += elapsed(refine_started);
            let cells_started = Instant::now();
            let committed = port
                .release_cells(&mut resident, &pending, CellLaw::Commit)?
                .forward
                .into_present()
                .ok_or("the commit returned no cells")?;
            let drawn = port
                .release_cells(&mut resident, &pending, CellLaw::Draw(keys))?
                .forward
                .into_present()
                .ok_or("the draw returned no cells")?;
            cost.release_cells += elapsed(cells_started);
            port.discard(&mut resident, Handle::Pending(pending))?;
            let commit_arm = committed.cells.first().map_or("none".into(), arm);
            let draw_cell = drawn.cells.first().ok_or("the draw decided no cell")?;
            let draw_face = draw_cell
                .face
                .iter()
                .map(|interval| format!("[{},{}]", interval.lower, interval.upper))
                .collect::<Vec<_>>()
                .join(",");
            println!(
                "release section={index} j={} commit={commit_arm} draw={} reading_bits={} face=[{draw_face}]",
                released.len(),
                arm(draw_cell),
                draw_cell.bits,
            );
            let Some(class) = draw_cell.class() else {
                stop = "held";
                break;
            };
            release_code.add(drawn_code(draw_cell, class).ok().as_ref());
            released.push(class);
            let next = boundary.observation.encode(&[class])?;
            moment = ingest(port, &mut resident, Some(moment), &next, &mut cost)?;
            if sections::closes(&released) {
                stop = "end_letter";
                break;
            }
        }
        port.discard(&mut resident, Handle::Moment(moment))?;
        let pieces = sections::pieces_of(&released);
        let body = match pieces.split_last() {
            Some((&Piece::End, body)) if stop == "end_letter" => body,
            _ => pieces.as_slice(),
        };
        let slips = pieces
            .iter()
            .filter(|piece| matches!(piece, Piece::Slip(_)))
            .count();
        println!(
            "released section={index} cells={} octets={} slips={slips} stop={stop} release_code_bits={} keys_read={} elapsed_ms={} {}",
            released.len(),
            pieces.len() - slips,
            release_code.bits(),
            keys.keys_read(),
            elapsed(started) / 1_000_000,
            cost.line(),
        );
        println!(
            "released_text section={index} begin\n{}\nreleased_text section={index} end",
            shown(body)
        );
    }
    Ok(())
}
