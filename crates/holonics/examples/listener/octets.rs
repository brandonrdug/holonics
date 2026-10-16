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

use std::collections::BTreeMap;
use std::{error::Error, time::Instant};

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};

use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{Carrier, Constitution, DepositReading, LinearLocus, Locus};
use holonics::hnn::encoding::Encoded;
use holonics::hnn::encoding::observed::PairedObservation;
use holonics::hnn::field::{ContactDeclaration, Current, Field, FieldDeclaration, RingDeclaration};
use holonics::hnn::paired::{PairedCarrier, PairingDeclaration};
use holonics::hnn::port::{Deposit, Handle, MomentId, ReceiptDetail};
use holonics::hnn::receiving::cells::{CellDecision, CellLaw};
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
            port.close_aeon(resident, &admitted)?;
            cost.close_aeon += elapsed(started);
            cost.close_aeons += 1;
        }
    }
    moment.ok_or_else(|| "an empty passage opened no moment".into())
}

/// The compare's code length at its target: the receiver population's scored face (the wave's faces
/// combined with the tree's at the causal address), the face the release draws from.
fn scored_code(detail: &ReceiptDetail) -> Result<ExactInterval> {
    match detail {
        ReceiptDetail::Compare { code_length, .. } => Ok(code_length.clone()),
        _ => Err("a compare returned no compare receipt".into()),
    }
}

/// The commit arm's answer-or-hold at the receiver's combined face, read before the target.
fn committed_classes<P: ExecutionPort>(
    port: &P,
    resident: &mut P::Resident,
    pending: &holonics::hnn::port::PendingId,
    cost: &mut Cost,
) -> Result<(String, Vec<usize>)>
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
    Ok((arm(cell), cell.classes.clone()))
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
    };
    let mut at = 0;
    while at < args.len() {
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
            other => return Err(format!("unknown argument {other}").into()),
        }
        at += 2;
    }
    if options.read.is_some() && options.release.is_some() {
        return Err(
            "teacher-forced read and question-only release require separate processes".into(),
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

pub fn run<P, Mount>(port: &P, args: &[String], mount_with: Mount) -> Result<()>
where
    P: ExecutionPort,
    P::Resident: ExposedResident,
    Mount: Fn(&Field, &Current, Constitution) -> std::result::Result<P::Resident, HnnError>,
{
    let options = options(args)?;
    let learn = sections_of(options.learn.as_ref(), options.learn_count)?;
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
    let mut resident = mount_with(&field, &Current::at_rest(&field), material)?;
    println!(
        "listener chart=octet_nibbles places={PLACES} classes={CLASSES} end_letter={:?} rings={PERIODS:?} offsets={OFFSETS:?} exponent={EXPONENT} depth={DEPTH} sources=[0] receiver_ring=2 aperture=1 tolerance=1/{CLASSES} pairing=c^1 population={population} longest_section_cells={longest} located_n_star={located} learn_sections={} release_sections={} keys={} max_release_octets={}",
        sections::end_cells(),
        learn.len(),
        release.len(),
        options.keys.as_deref().unwrap_or("none"),
        options.max_release_octets,
    );
    let mut stream = Stream::new();
    let mut factor_releases = FactorReleases::default();
    let mut run_code = CodeSum::default();
    let mut run_cost = Cost::default();
    let run_started = Instant::now();
    for (index, section) in learn.iter().enumerate() {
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
        boundary.current(&field, resident.constitution(), &mut cost)?;
        let encoded = boundary.observation.encode(&source)?;
        let mut moment = ingest(port, &mut resident, None, &encoded, &mut cost)?;
        for &class in &source {
            stream.count(class);
        }
        let mut features = Vec::new();
        let mut maximal_runs: BTreeMap<Vec<usize>, u64> = BTreeMap::new();
        let mut wave = CodeSum::default();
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
            let (committed, maximal) = committed_classes(port, &mut resident, &pending, &mut cost)?;
            *maximal_runs.entry(maximal.clone()).or_default() += 1;
            let kt = stream.code(class);
            let target_cell = boundary.observation.encode(&[class])?;
            let compare_started = Instant::now();
            let (staged, compared) = port.compare(&mut resident, pending, &target_cell)?;
            let compare_ns = elapsed(compare_started);
            cost.compare += compare_ns;
            let sealed = scored_code(&compared.receipt.detail)?;
            code.add(&sealed);
            features.extend(
                compared
                    .deposit
                    .present()
                    .map(|deposit| receiving_features(deposit, phases.ring()))
                    .ok_or("compare returned no staged deposit")?,
            );
            let deposit_started = Instant::now();
            let deposited = port.deposit(&mut resident, staged)?;
            let deposit_ns = elapsed(deposit_started);
            let stepped = deposited
                .deposit
                .present()
                .map(stepped_families)
                .unwrap_or_default();
            if let Some(reading) = deposited.deposit.present() {
                factor_releases.add(reading, resident.constitution())?;
            }
            cost.deposit += deposit_ns;
            boundary.current(&field, resident.constitution(), &mut cost)?;
            let next = boundary.observation.encode(&[class])?;
            moment = ingest(port, &mut resident, Some(moment), &next, &mut cost)?;
            stream.count(class);
            println!(
                "cell section={index} j={j} class={class} sealed=[{},{}] wave=[{},{}] commit={committed} kt0={}/{} kt2={}/{} kt4={}/{} refine_ns={refine_ns} compare_ns={compare_ns} deposit_ns={deposit_ns} cell_ns={} steps={stepped}",
                sealed.lower,
                sealed.upper,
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
            "section index={index} source_cells={} target_cells={} sealed_bits={} wave_bits={} {section_baselines} committed_classes={maximal_runs:?} precision_event={precision_applied} commit={} exact_constitution_bits={} bits_by_locus=[{by_locus}] factor_release={} resident_state_bits={} elapsed_ms={} {}",
            source.len(),
            target.len(),
            code.bits(),
            wave.bits(),
            resident.constitution().commit(),
            resident.constitution().exact_bits(),
            factor_releases.line(),
            resident.state_bits(),
            elapsed(started) / 1_000_000,
            cost.line(),
        );
        run_code.merge(&code);
        run_cost.merge(&cost);
    }
    if !learn.is_empty() {
        let cells = u128::from(run_code.cells.max(1));
        let learning = run_cost.refine + run_cost.compare + run_cost.deposit;
        println!(
            "learned sections={} target_cells={} sealed_bits={} {} learning_ns_per_target_cell={} rem {} wall_ns={} {}",
            learn.len(),
            run_code.cells,
            run_code.bits(),
            stream.bits(),
            learning / cells,
            learning % cells,
            elapsed(run_started),
            run_cost.line(),
        );
    }
    // The read: each section's target read teacher-forced through the learned constitution, with no
    // compare and no deposit, so the material and the observation chart hold still across the
    // section and the code is the learned face's on that passage.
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
            wave.add(&face.code_length(class)?);
            let (_, maximal) = committed_classes(port, &mut resident, &pending, &mut cost)?;
            if maximal == [class] {
                single_hits += 1;
            }
            let target_cell = boundary.observation.encode(&[class])?;
            let compare_started = Instant::now();
            let (staged, compared) = port.compare(&mut resident, pending, &target_cell)?;
            cost.compare += elapsed(compare_started);
            let sealed = scored_code(&compared.receipt.detail)?;
            code.add(&sealed);
            phase_bits[j % 2].add(&sealed);
            frozen.code(class);
            frozen.advance(class);
            port.discard(&mut resident, Handle::Staged(staged))?;
            let next = boundary.observation.encode(&[class])?;
            moment = ingest(port, &mut resident, Some(moment), &next, &mut cost)?;
        }
        port.discard(&mut resident, Handle::Moment(moment))?;
        println!(
            "read section={index} source_cells={} target_cells={} sealed_bits={} wave_bits={} frozen_{} high_nibble_bits={} low_nibble_bits={} single_committed_hits={single_hits} elapsed_ms={} {}",
            source.len(),
            target.len(),
            code.bits(),
            wave.bits(),
            frozen.bits().replace(" kt", " frozen_kt"),
            phase_bits[0].bits(),
            phase_bits[1].bits(),
            elapsed(started) / 1_000_000,
            cost.line(),
        );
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
            "released section={index} cells={} octets={} slips={slips} stop={stop} keys_read={} elapsed_ms={} {}",
            released.len(),
            pieces.len() - slips,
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
