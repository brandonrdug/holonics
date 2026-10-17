//! [definition; agent-inferred, October 16] The whole resident passage, format version 4.
//!
//! Retain exactly the operands admitted future actions may read: the lift, optional one open
//! moment, aeon, first-law balance, charts, address including held contact-site kinds,
//! admitted declaring phases, handle counter and the one arrived comparison/opening.
//! Arrived is a bounded contemporary operand, not a history or a frozen material cut.
//! Immediate close, or ingest then close without another compare, may read it.
//!
//! Version 2 is explicitly migrated: its old deposition interval becomes the deposited subtotal,
//! while published and its count start at zero to represent the absence of recorded publication
//! bookkeeping, not to claim no publication occurred. Re-saving writes version 4, so this is a
//! semantic migration, not byte identity.
//! Version 4 retains the exact receiver executed by the successful refine, separately from
//! the admitted future family. Close may narrow that family while the arrived operand remains
//! needed by the continuous first law and carried staged deposits. This replaces the old
//! current-family allowlist with structurally validated producer consistency. The duplicate
//! detects inconsistent operands, not coordinated edits or authenticated historical execution.
//! In particular it does not recompute historical rank at contemporary material. Versions 2/3
//! still require their original exact saved-family match; an orphan is refused, not reconstructed.
//! An unversioned passage cannot reconstruct omitted arrived operands or held kinds and is refused
//! at mount. Constitution-only states remain a narrower remount. No inferred empty Arrived or
//! borrowed live predecessor is admitted.

use super::*;
use crate::aeon::EnclosedBalance;
use crate::hnn::constitution::ContinuingState;
use crate::hnn::state_text::{Next, counted, keyed, refused, value, values};

/// The aeon-local counters and its opening lift, retained with the resident passage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidentAeon {
    pub awaiting: bool,
    pub keys_admitted: bool,
    pub opening: Vec<BigInt>,
    pub cells: u64,
    pub closed: u64,
}

/// The one arrived comparison and its actual target/opening operands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidentArrived {
    pub ratio: PendingRatio,
    /// Exact receiver executed at refine; distinct from the current future family.
    pub producing_receiver: ReceivingPhases,
    pub targets: Vec<usize>,
    pub opening: WordOpening,
}

/// Validated resident passage fields shared by host and device realizations.
///
/// Construct with [`ResidentPassage::new`] or read version-4 text (with explicit version-2/3
/// migration) through
/// [`ResidentPassage::from_text`]. Both routes validate by the same parser; `to_text` is the sole
/// passage serializer used by host and CUDA.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidentPassageParts {
    pub current: Current,
    pub admitted: Vec<ReceivingPhases>,
    pub opens: Opens,
    pub next_handle: u64,
    pub released_bits: u64,
    pub moment: Option<(MomentId, SourceMoment)>,
    pub aeon: ResidentAeon,
    pub balance: EnclosedBalance,
    pub charts: Charts,
    pub address: ActiveAddress,
    pub arrived: Option<ResidentArrived>,
}

/// The complete, validated resident continuation carried inside `ContinuingState` v2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidentPassage {
    parts: ResidentPassageParts,
}

impl ResidentPassage {
    /// Validate typed native operands with the same checks used when loading a saved passage.
    pub fn new(
        field: &Field,
        constitution: &Constitution,
        parts: ResidentPassageParts,
    ) -> Result<Self, HnnError> {
        let text = write_passage(&parts);
        Self::from_text(field, constitution, &text)
    }

    /// Read the native version-4 passage format, or explicitly migrate versions 2/3, against its
    /// field and contemporary material.
    pub fn from_text(
        field: &Field,
        constitution: &Constitution,
        text: &str,
    ) -> Result<Self, HnnError> {
        let mut lines = text.lines();
        let mut next = |what: &'static str| lines.next().ok_or(HnnError::ContinuingState { what });
        let (current, admitted, opens, version) = read_opening(field, &mut next)?;
        let counter: Vec<u64> = counted(
            next("the handle counter")?,
            "handle-counter",
            1,
            "the handle counter",
        )?;
        if counter[0] == u64::MAX {
            return refused("an exhausted resident handle counter");
        }
        let released: Vec<u64> = counted(
            next("the released-bit reading")?,
            "released-bits",
            1,
            "the released-bit reading",
        )?;
        let slot = keyed(
            next("the open moment slot")?,
            "moment-slot",
            "the open moment slot",
        )?;
        let moment = match slot.as_slice() {
            ["-"] => None,
            [id] => {
                let id: u64 = value(Some(id), "the open moment handle")?;
                if id == 0 || id > counter[0] {
                    return refused("the open moment handle against the counter");
                }
                Some((
                    MomentId(id),
                    SourceMoment::read(field, next("the moment")?, &mut next)?,
                ))
            }
            _ => return refused("the open moment slot"),
        };
        if let Some((_, moment)) = &moment {
            SourceCapacity::checked_of(moment, field, &current)?;
        }
        let aeon: Vec<u64> = counted(next("the aeon")?, "aeon", 4, "the aeon")?;
        if aeon[0] > 1 || aeon[1] > 1 {
            return refused("the aeon");
        }
        let opening: Vec<BigInt> = values(
            &keyed(
                next("the aeon's opening")?,
                "aeon-opening",
                "the aeon's opening",
            )?,
            "the aeon's opening",
        )?;
        Current::at(field, opening.clone())?;
        let balance = read_balance(version, &mut next)?;
        let charts = Charts::read(next("the charts")?, &mut next)?;
        charts.validate_for(field)?;
        let prototype = ActiveAddress::of_field(field, &current, constitution)?;
        let address = prototype.continued(next("the address register")?, &mut next)?;
        validate_address(field, &address)?;
        let address_opening = if aeon[0] == 1 {
            current.lift()
        } else {
            &opening
        };
        if !address.reader().agrees(field, &current, address_opening) {
            return Err(HnnError::Shape {
                what: "the saved address register's clock against the lift point",
                expected: field.rings().len(),
                found: 0,
            });
        }
        let arrived = match keyed(
            next("the arrived operand")?,
            "arrived",
            "the arrived operand",
        )?
        .as_slice()
        {
            ["none"] => None,
            ["some"] => {
                let ratio = PendingRatio::read_saved(field, &address, &mut next)?;
                let producing_receiver = if version >= 4 {
                    let phases = ReceivingPhases::read_saved(
                        field,
                        next("the arrived producing receiver")?,
                    )?;
                    if phases.observation_partition() != field.receiving_context(phases.ring()) {
                        return refused(
                            "the producing receiver's observation partition against its field",
                        );
                    }
                    if &phases != ratio.phases() {
                        return refused("the arrived ratio against its exact producing receiver");
                    }
                    phases
                } else {
                    // Legacy text has no independent producer operand. Preserve its old strict
                    // acceptance, and never fabricate an orphan's missing historical witness.
                    admitted.iter().find(|phases| *phases == ratio.phases()).cloned()
                        .ok_or(HnnError::ContinuingState {
                            what: "the legacy arrived ratio's receiver outside its saved admitted family",
                        })?
                };
                validate_address(field, ratio.address())?;
                let ratio_current = ratio.current(field)?;
                SourceCapacity::checked_of(ratio.moment(), field, &ratio_current)?;
                if ratio.commit() > constitution.commit() {
                    return refused("the producing commit past the saved constitution");
                }
                let targets: Vec<usize> = values(
                    &keyed(
                        next("the arrived targets")?,
                        "targets",
                        "the arrived targets",
                    )?,
                    "the arrived targets",
                )?;
                if targets.len() != ratio.phases().aperture()
                    || targets.iter().any(|&target| target >= field.alphabet())
                {
                    return refused("the arrived targets against their aperture and alphabet");
                }
                // An arrived ratio has already passed its actual refine. A partitioned
                // reader must therefore retain one realized outcome for every phase.
                ratio.observed_addresses(&targets)?;
                Some(ResidentArrived {
                    producing_receiver,
                    ratio,
                    targets,
                    opening: read_word_opening(field, &mut next)?,
                })
            }
            _ => return refused("the arrived operand"),
        };
        if next("the passage's end").is_ok() {
            return refused("the passage's end");
        }
        Ok(Self {
            parts: ResidentPassageParts {
                current,
                admitted,
                opens,
                next_handle: counter[0],
                released_bits: released[0],
                moment,
                aeon: ResidentAeon {
                    awaiting: aeon[0] == 1,
                    keys_admitted: aeon[1] == 1,
                    opening,
                    cells: aeon[2],
                    closed: aeon[3],
                },
                balance,
                charts,
                address,
                arrived,
            },
        })
    }

    /// The exact native v4 passage text, including all arrived and mode-view operands.
    pub fn to_text(&self) -> String {
        write_passage(&self.parts)
    }

    pub fn parts(&self) -> &ResidentPassageParts {
        &self.parts
    }

    pub fn into_parts(self) -> ResidentPassageParts {
        self.parts
    }
}

impl ContinuingState {
    /// Attach the shared native passage codec to this exact learned constitution state.
    pub fn with_resident_passage(self, passage: ResidentPassage) -> Self {
        self.with_passage(Some(passage.to_text()))
    }

    /// Decode and validate this state's resident passage against its declared opening material.
    pub fn resident_passage(
        &self,
        field: &Field,
        opening: &Constitution,
    ) -> Result<Option<ResidentPassage>, HnnError> {
        let Some(text) = self.passage() else {
            return Ok(None);
        };
        let constitution = opening.clone().continued(self)?;
        Ok(Some(ResidentPassage::from_text(
            field,
            &constitution,
            text,
        )?))
    }
}

fn write_passage(parts: &ResidentPassageParts) -> String {
    let mut s = String::new();
    line(&mut s, "resident-passage", [4]);
    line(
        &mut s,
        "opens",
        [match parts.opens {
            Opens::AtRest => "rest",
            Opens::OnMotion => "motion",
        }],
    );
    line(&mut s, "admitted", [parts.admitted.len()]);
    for phases in &parts.admitted {
        phases.write_saved(&mut s);
    }
    line(&mut s, "lift", parts.current.lift());
    line(&mut s, "handle-counter", [parts.next_handle]);
    line(&mut s, "released-bits", [parts.released_bits]);
    match &parts.moment {
        None => line(&mut s, "moment-slot", ["-".to_string()]),
        Some((id, moment)) => {
            line(&mut s, "moment-slot", [id.0.to_string()]);
            moment.write(&mut s);
        }
    }
    s += &format!(
        "aeon {} {} {} {}\n",
        u8::from(parts.aeon.awaiting),
        u8::from(parts.aeon.keys_admitted),
        parts.aeon.cells,
        parts.aeon.closed
    );
    line(&mut s, "aeon-opening", &parts.aeon.opening);
    write_balance(&mut s, &parts.balance);
    parts.charts.write(&mut s);
    parts.address.write(&mut s);
    match &parts.arrived {
        None => line(&mut s, "arrived", ["none"]),
        Some(arrived) => {
            line(&mut s, "arrived", ["some"]);
            arrived.ratio.write_saved(&mut s);
            arrived.producing_receiver.write_saved(&mut s);
            line(&mut s, "targets", &arrived.targets);
            write_opening(&mut s, &arrived.opening);
        }
    }
    s
}

impl Resident {
    /// Save between windows, refusing open pending/staged handles, stopped deposition and
    /// multiple open moments. A passage is retained even when no moment is open.
    pub fn continuing_state(&self, ring: usize) -> Result<ContinuingState, HnnError> {
        self.admit_exact_current()?;
        if self.receiving_chart.is_some() {
            return refused("a receiving codec chart whose passage serialization is not admitted");
        }
        if !self.pending.is_empty() || !self.staged.is_empty() {
            return refused("a resident with an open pending ratio or staged deposit");
        }
        if self.stop.is_some() {
            return refused("a resident whose deposits have stopped");
        }
        if self.moments.len() > 1 {
            return refused("a resident with more than one open moment");
        }
        if self.next == u64::MAX {
            return refused("an exhausted resident handle counter");
        }
        let parts = ResidentPassageParts {
            current: self.current.clone(),
            admitted: self.admitted.clone(),
            opens: self.opens,
            next_handle: self.next,
            released_bits: self.released_bits,
            moment: self
                .moments
                .iter()
                .next()
                .map(|(id, moment)| (*id, moment.clone())),
            aeon: ResidentAeon {
                awaiting: self.aeon.awaiting,
                keys_admitted: self.aeon.keys_admitted,
                opening: self.aeon.opening.clone(),
                cells: self.aeon.cells,
                closed: self.aeon.closed,
            },
            balance: self.ledger.balance().clone(),
            charts: self.charts.clone(),
            address: self.address.clone(),
            arrived: self.arrived.as_ref().map(|arrived| ResidentArrived {
                ratio: arrived.ratio.clone(),
                producing_receiver: arrived.producing_receiver.clone(),
                targets: arrived.targets.clone(),
                opening: arrived.opening.clone(),
            }),
        };
        let passage = ResidentPassage::new(&self.field, &self.constitution, parts)?;
        Ok(self
            .constitution
            .continuing_state(ring)?
            .with_carry(self.carried.clone())
            .with_founding(self.founding.clone(), self.staged_founding)
            .with_resident_passage(passage))
    }

    /// Restore only after all saved operands have been read and checked. The resident is owned
    /// privately throughout this method; an error publishes no partially restored resident.
    pub(super) fn with_passage(mut self, passage: ResidentPassage) -> Result<Self, HnnError> {
        let parts = passage.into_parts();
        if parts.opens != self.opens {
            return refused("the saved passage against the declared reception");
        }
        self.current = parts.current;
        self.moments.clear();
        if let Some((id, moment)) = parts.moment {
            self.moments.insert(id, moment);
        }
        self.next = parts.next_handle;
        self.released_bits = parts.released_bits;
        self.aeon = AeonState {
            awaiting: parts.aeon.awaiting,
            keys_admitted: parts.aeon.keys_admitted,
            opening: parts.aeon.opening,
            cells: parts.aeon.cells,
            closed: parts.aeon.closed,
        };
        self.ledger = EnclosedLedger::resumed(parts.balance);
        self.charts = parts.charts;
        self.address = parts.address;
        self.admitted = parts.admitted;
        self.arrived = parts.arrived.map(|arrived| Arrived {
            ratio: arrived.ratio,
            producing_receiver: arrived.producing_receiver,
            targets: arrived.targets,
            opening: arrived.opening,
        });
        Ok(self)
    }
}

fn read_opening<'a>(
    field: &Field,
    next: Next<'_, 'a>,
) -> Result<(Current, Vec<ReceivingPhases>, Opens, u64), HnnError> {
    let version: Vec<u64> = counted(
        next("the resident passage version")?,
        "resident-passage",
        1,
        "the resident passage version",
    )?;
    if version[0] != 2 && version[0] != 3 && version[0] != 4 {
        return refused("the resident passage version (expected 2, 3 or 4)");
    }
    let opens = match keyed(
        next("the declared opening")?,
        "opens",
        "the declared opening",
    )?
    .as_slice()
    {
        ["rest"] => Opens::AtRest,
        ["motion"] => Opens::OnMotion,
        _ => return refused("the declared opening"),
    };
    let count: Vec<usize> = counted(
        next("the admitted family")?,
        "admitted",
        1,
        "the admitted family",
    )?;
    let admitted = (0..count[0])
        .map(|_| {
            let phases = ReceivingPhases::read_saved(field, next("an admitted receiver")?)?;
            if !phases.is_declared_restriction(field)? {
                return refused("the saved admitted family against its field's declaration");
            }
            Ok(phases)
        })
        .collect::<Result<Vec<_>, HnnError>>()?;
    let lift: Vec<BigInt> = values(
        &keyed(next("the lift point")?, "lift", "the lift point")?,
        "the lift point",
    )?;
    Ok((Current::at(field, lift)?, admitted, opens, version[0]))
}

fn validate_address(field: &Field, address: &ActiveAddress) -> Result<(), HnnError> {
    let family = field.letter_family();
    let alphabet = field.alphabet();
    let feature_codes = family.letters().codes();
    for letter in address.letters() {
        match letter {
            Letter::Boundary => {}
            Letter::Cell(cell) if family.is_empty() && *cell < alphabet => {}
            Letter::Bundle(bundle)
                if !family.is_empty()
                    && bundle.cell < alphabet
                    && u64::from(bundle.features) < feature_codes => {}
            _ => return refused("the address letters against the field's declared family"),
        }
    }
    Ok(())
}

fn write_opening(s: &mut String, opening: &WordOpening) {
    match opening {
        WordOpening::Rest => line(s, "arrived-opening", ["rest"]),
        WordOpening::Received { carry, absorption } => {
            line(
                s,
                "arrived-opening",
                [match absorption {
                    Absorption::Nothing => "nothing",
                    Absorption::Complete => "complete",
                }],
            );
            carry.write(s);
        }
    }
}

fn read_word_opening<'a>(field: &Field, next: Next<'_, 'a>) -> Result<WordOpening, HnnError> {
    let what = "the arrived word opening";
    let words = keyed(next(what)?, "arrived-opening", what)?;
    let absorption = match words.as_slice() {
        ["rest"] => return Ok(WordOpening::Rest),
        ["nothing"] => Absorption::Nothing,
        ["complete"] => Absorption::Complete,
        _ => return refused(what),
    };
    let carry = ReceptionCarry::read(next("the arrived carry")?, next)?;
    if !carry.fits(field) {
        return refused("the arrived carry against the field's shape");
    }
    Ok(WordOpening::Received { carry, absorption })
}

fn line<T: ToString>(s: &mut String, key: &str, values: impl IntoIterator<Item = T>) {
    crate::hnn::state_text::line(s, key, values);
}

fn write_interval(s: &mut String, key: &str, interval: Option<&ExactInterval>) {
    match interval {
        Some(interval) => line(s, key, [&interval.lower, &interval.upper]),
        None => line(s, key, ["-"]),
    }
}

/// The first law's balance of the aeon in progress. Version 3 writes
/// `ledger exchanges depositions publications arrivals cells widening`, followed by `exchange`,
/// inclusive `deposition`, independent `deposited` and `published` subtotals, then `opening`,
/// `closing`, `arrived` enclosures. Version 2 omitted publication and its subtotal: migration maps
/// its old deposition interval to `deposited`, and sets `published` and `publications` to zero to
/// indicate no recorded publication bookkeeping, not to assert none occurred.
fn write_balance(s: &mut String, balance: &EnclosedBalance) {
    *s += &format!(
        "ledger {} {} {} {} {} {}\n",
        balance.exchanges,
        balance.depositions,
        balance.publications,
        balance.arrivals,
        balance.cells,
        balance.widening
    );
    write_interval(s, "exchange", Some(&balance.exchange));
    write_interval(s, "deposition", Some(&balance.deposition));
    write_interval(s, "deposited", Some(&balance.deposited));
    write_interval(s, "published", Some(&balance.published));
    write_interval(s, "opening", balance.opening.as_ref());
    write_interval(s, "closing", balance.closing.as_ref());
    write_interval(s, "arrived", Some(&balance.arrived));
}

fn read_interval(
    line: &str,
    key: &str,
    what: &'static str,
) -> Result<Option<ExactInterval>, HnnError> {
    let words = keyed(line, key, what)?;
    match words[..] {
        ["-"] => Ok(None),
        [lower, upper] => Ok(Some(ExactInterval {
            lower: value(Some(&lower), what)?,
            upper: value(Some(&upper), what)?,
        })),
        _ => refused(what),
    }
}

fn read_balance<'a>(version: u64, next: Next<'_, 'a>) -> Result<EnclosedBalance, HnnError> {
    let what = "the first law's balance";
    let words = keyed(next(what)?, "ledger", what)?;
    let whole =
        |interval: Option<ExactInterval>| interval.ok_or(HnnError::ContinuingState { what });
    match version {
        2 => {
            let [exchanges, depositions, arrivals, cells, widening] = words[..] else {
                return refused(what);
            };
            let exchange = whole(read_interval(next(what)?, "exchange", what)?)?;
            let deposition = whole(read_interval(next(what)?, "deposition", what)?)?;
            let opening = read_interval(next(what)?, "opening", what)?;
            let closing = read_interval(next(what)?, "closing", what)?;
            let arrived = whole(read_interval(next(what)?, "arrived", what)?)?;
            Ok(EnclosedBalance {
                exchanges: value(Some(&exchanges), what)?,
                depositions: value(Some(&depositions), what)?,
                publications: 0,
                arrivals: value(Some(&arrivals), what)?,
                cells: value(Some(&cells), what)?,
                widening: value(Some(&widening), what)?,
                exchange,
                deposited: deposition.clone(),
                published: zero_interval(),
                deposition,
                opening,
                closing,
                arrived,
            })
        }
        3 | 4 => {
            let [
                exchanges,
                depositions,
                publications,
                arrivals,
                cells,
                widening,
            ] = words[..]
            else {
                return refused(what);
            };
            let exchange = whole(read_interval(next(what)?, "exchange", what)?)?;
            let deposition = whole(read_interval(next(what)?, "deposition", what)?)?;
            let deposited = whole(read_interval(next(what)?, "deposited", what)?)?;
            let published = whole(read_interval(next(what)?, "published", what)?)?;
            if exact_plus(&deposited, &published) != deposition {
                return refused("the v3 deposition subtotals against their inclusive total");
            }
            let opening = read_interval(next(what)?, "opening", what)?;
            let closing = read_interval(next(what)?, "closing", what)?;
            let arrived = whole(read_interval(next(what)?, "arrived", what)?)?;
            Ok(EnclosedBalance {
                exchanges: value(Some(&exchanges), what)?,
                depositions: value(Some(&depositions), what)?,
                publications: value(Some(&publications), what)?,
                arrivals: value(Some(&arrivals), what)?,
                cells: value(Some(&cells), what)?,
                widening: value(Some(&widening), what)?,
                exchange,
                deposition,
                deposited,
                published,
                opening,
                closing,
                arrived,
            })
        }
        _ => refused("the resident passage version for its first-law balance"),
    }
}

fn exact_plus(a: &ExactInterval, b: &ExactInterval) -> ExactInterval {
    ExactInterval {
        lower: &a.lower + &b.lower,
        upper: &a.upper + &b.upper,
    }
}

fn zero_interval() -> ExactInterval {
    ExactInterval::point(Rat::zero())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ratio::rat;

    fn balance_text(version: u64, text: &str) -> Result<EnclosedBalance, HnnError> {
        let mut lines = text.lines();
        let mut next = |what| lines.next().ok_or(HnnError::ContinuingState { what });
        read_balance(version, &mut next)
    }

    fn version_two_passage(text: &str) -> String {
        let mut old = String::new();
        for line in text.lines() {
            if line.starts_with("resident-passage ") {
                old.push_str("resident-passage 2\n");
            } else if line.starts_with("ledger ") {
                let fields: Vec<_> = line.split_whitespace().collect();
                assert_eq!(fields.len(), 7);
                old.push_str(&format!(
                    "ledger {} {} {} {} {}\n",
                    fields[1], fields[2], fields[4], fields[5], fields[6]
                ));
            } else if line.starts_with("deposited ") || line.starts_with("published ") {
                continue;
            } else {
                old.push_str(line);
                old.push('\n');
            }
        }
        old
    }

    fn arrived_resident(outside_future: bool) -> (Reference, Resident) {
        use crate::hnn::tests::{learning, support};
        let field = learning::chain();
        let reference = Reference::campaign_one();
        let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
        let (moment, _) = reference
            .ingest(&mut resident, None, &support::encoded(&field, &[0]))
            .unwrap();
        let phases = if outside_future {
            let mut declaration = field.receivers()[0].clone();
            declaration.tolerance /= crate::ratio::integer(2);
            ReceivingPhases::declare(
                &field,
                resident.constitution(),
                resident.current(),
                &declaration,
            )
            .unwrap()
        } else {
            resident.admitted()[0].clone()
        };
        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let targets = support::encoded(&field, &vec![0; phases.aperture()]);
        let (staged, _) = reference.compare(&mut resident, pending, &targets).unwrap();
        reference
            .discard(&mut resident, Handle::Staged(staged))
            .unwrap();
        (reference, resident)
    }

    fn legacy_three(text: &str) -> String {
        // The last phases line is v4's producer witness, after the complete ratio.
        let last = text
            .lines()
            .collect::<Vec<_>>()
            .iter()
            .rposition(|line| line.starts_with("phases "))
            .unwrap();
        text.lines()
            .enumerate()
            .filter_map(|(i, line)| {
                if i == last {
                    None
                } else if line.starts_with("resident-passage ") {
                    Some("resident-passage 3".to_owned())
                } else {
                    Some(line.to_owned())
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
            + "\n"
    }

    #[test]
    fn producing_receiver_allows_native_non_future_receiver_but_legacy_refuses_orphan() {
        let (_, resident) = arrived_resident(true);
        let state = resident
            .continuing_state(resident.field.sources()[0])
            .unwrap();
        let text = state.passage().unwrap();
        let passage =
            ResidentPassage::from_text(&resident.field, resident.constitution(), text).unwrap();
        let arrived = passage.parts().arrived.as_ref().unwrap();
        assert!(
            !passage
                .parts()
                .admitted
                .contains(&arrived.producing_receiver)
        );
        assert_eq!(&arrived.producing_receiver, arrived.ratio.phases());
        let old = legacy_three(text);
        assert!(
            ResidentPassage::from_text(&resident.field, resident.constitution(), &old).is_err()
        );
        let old = version_two_passage(&old);
        assert!(
            ResidentPassage::from_text(&resident.field, resident.constitution(), &old).is_err()
        );
    }

    #[test]
    fn producing_receiver_legacy_matching_family_migrates_exactly() {
        let (_, resident) = arrived_resident(false);
        let state = resident
            .continuing_state(resident.field.sources()[0])
            .unwrap();
        let old = legacy_three(state.passage().unwrap());
        for text in [old.clone(), version_two_passage(&old)] {
            let passage =
                ResidentPassage::from_text(&resident.field, resident.constitution(), &text)
                    .unwrap();
            let arrived = passage.parts().arrived.as_ref().unwrap();
            assert_eq!(&arrived.producing_receiver, arrived.ratio.phases());
            assert!(passage.to_text().starts_with("resident-passage 4\n"));
        }
    }

    #[test]
    fn producing_receiver_rejects_shape_valid_one_sided_changes() {
        let (_, resident) = arrived_resident(false);
        let state = resident
            .continuing_state(resident.field.sources()[0])
            .unwrap();
        let text = state.passage().unwrap();
        let lines: Vec<_> = text.lines().collect();
        let witness = lines
            .iter()
            .rposition(|line| line.starts_with("phases "))
            .unwrap();
        let original: Vec<_> = lines[witness]
            .split_whitespace()
            .map(str::to_owned)
            .collect();
        let mut variants = Vec::new();
        let mut depth = original.clone();
        depth[6] = (depth[6].parse::<usize>().unwrap() + 1).to_string();
        variants.push(depth);
        let mut aperture = original.clone();
        aperture[3] = "1".into();
        variants.push(aperture);
        let mut rank = original.clone();
        let old_rank = rank[7].parse::<usize>().unwrap();
        let aperture = rank[3].parse::<usize>().unwrap();
        rank[7] = if old_rank > aperture {
            old_rank - 1
        } else {
            old_rank + 1
        }
        .to_string();
        variants.push(rank);
        let mut tolerance = original.clone();
        let tol: Rat = tolerance[5].parse().unwrap();
        tolerance[5] = (&tol / crate::ratio::integer(2)).to_string();
        tolerance[4] = (tolerance[4].parse::<u64>().unwrap() * 2).to_string();
        variants.push(tolerance);
        let mut scope = original.clone();
        scope[8] = if scope[8] == "linear" {
            "tangent-at-rest"
        } else {
            "linear"
        }
        .into();
        variants.push(scope);
        for words in variants {
            let changed = words.join(" ");
            assert!(
                ReceivingPhases::read_saved(&resident.field, &changed).is_ok(),
                "{changed}"
            );
            let mut bad = lines.clone();
            bad[witness] = &changed;
            assert!(matches!(
                ResidentPassage::from_text(
                    &resident.field,
                    resident.constitution(),
                    &bad.join("\n")
                ),
                Err(HnnError::ContinuingState {
                    what: "the arrived ratio against its exact producing receiver"
                })
            ));
        }
        for (index, invalid) in [
            (1, resident.field.rings().len().to_string()),
            (2, (original[2].parse::<usize>().unwrap() + 1).to_string()),
        ] {
            let mut words = original.clone();
            words[index] = invalid;
            let changed = words.join(" ");
            assert!(ReceivingPhases::read_saved(&resident.field, &changed).is_err());
            let mut bad = lines.clone();
            bad[witness] = &changed;
            assert!(
                ResidentPassage::from_text(
                    &resident.field,
                    resident.constitution(),
                    &bad.join("\n")
                )
                .is_err()
            );
        }
        let mut bad_partition = original;
        bad_partition.push("receiving-section-v1".into());
        let changed = bad_partition.join(" ");
        assert!(ReceivingPhases::read_saved(&resident.field, &changed).is_ok());
        let mut bad = lines;
        bad[witness] = &changed;
        assert!(matches!(
            ResidentPassage::from_text(&resident.field, resident.constitution(), &bad.join("\n")),
            Err(HnnError::ContinuingState {
                what: "the producing receiver's observation partition against its field"
            })
        ));
    }

    #[test]
    fn version_two_balance_migrates_without_inventing_publication_bookkeeping() {
        let exchange = ExactInterval::new(rat(-1, 4), rat(1, 8)).unwrap();
        let old_deposition = ExactInterval::new(rat(1, 2), rat(3, 4)).unwrap();
        let opening = ExactInterval::point(rat(2, 1));
        let closing = ExactInterval::point(rat(3, 1));
        let arrived = ExactInterval::point(rat(5, 1));
        let mut legacy = format!("ledger 4 2 3 7 {}\n", rat(1, 16));
        write_interval(&mut legacy, "exchange", Some(&exchange));
        write_interval(&mut legacy, "deposition", Some(&old_deposition));
        write_interval(&mut legacy, "opening", Some(&opening));
        write_interval(&mut legacy, "closing", Some(&closing));
        write_interval(&mut legacy, "arrived", Some(&arrived));

        let migrated = balance_text(2, &legacy).unwrap();
        assert_eq!(migrated.exchanges, 4);
        assert_eq!(migrated.depositions, 2);
        assert_eq!(migrated.publications, 0);
        assert_eq!(migrated.deposition, old_deposition);
        assert_eq!(migrated.deposited, old_deposition);
        assert_eq!(migrated.published, zero_interval());

        // Saving a migrated balance emits the v3 shape. It is a semantic migration, not a
        // byte-for-byte preservation of the old passage representation.
        let mut current = String::new();
        write_balance(&mut current, &migrated);
        assert!(current.starts_with(&format!("ledger 4 2 0 3 7 {}\n", rat(1, 16))));
        assert_eq!(balance_text(3, &current).unwrap(), migrated);
    }

    #[test]
    fn version_three_rejects_deposition_subtotals_that_do_not_add_to_the_total() {
        let exchange = ExactInterval::point(rat(0, 1));
        let inclusive = ExactInterval::point(rat(3, 4));
        let mut bad = EnclosedBalance {
            exchange,
            deposition: inclusive.clone(),
            deposited: inclusive,
            published: ExactInterval::point(rat(1, 4)),
            opening: Some(ExactInterval::point(rat(1, 1))),
            closing: Some(ExactInterval::point(rat(7, 4))),
            widening: Rat::zero(),
            exchanges: 0,
            depositions: 1,
            publications: 1,
            arrivals: 1,
            cells: 1,
            arrived: ExactInterval::point(rat(1, 1)),
        };
        let mut encoded = String::new();
        write_balance(&mut encoded, &bad);
        assert!(balance_text(3, &encoded).is_err());

        bad.deposition = exact_plus(&bad.deposited, &bad.published);
        let mut encoded = String::new();
        write_balance(&mut encoded, &bad);
        assert_eq!(balance_text(3, &encoded).unwrap(), bad);
    }

    #[test]
    fn a_continuing_state_loads_a_version_two_passage_and_migrates_its_balance() {
        use crate::aeon::EnclosedLedger;
        use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Constitution, ContinuingState};
        use crate::hnn::field::Current;
        use crate::hnn::reference::Reference;

        let field = crate::hnn::tests::learning::chain();
        let reference = Reference::campaign_one();
        let resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
        let state = resident.continuing_state(field.sources()[0]).unwrap();
        let opening = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap();
        let passage = state.resident_passage(&field, &opening).unwrap().unwrap();
        let mut parts = passage.into_parts();

        let mut ledger = EnclosedLedger::new();
        ledger.arrive(ExactInterval::point(rat(1, 1)), 2);
        ledger.deposit(ExactInterval::point(rat(2, 1))).unwrap();
        ledger.publish(ExactInterval::point(rat(3, 1))).unwrap();
        parts.balance = ledger.close();
        let v3 = ResidentPassage::new(&field, resident.constitution(), parts)
            .unwrap()
            .to_text();
        let v2 = version_two_passage(&v3);

        // The outer continuing-state text load retains its v2 passage, then the passage reader
        // receives version 2 and applies the explicit first-law migration.
        let old_state = state.with_passage(Some(v2.clone()));
        let loaded = ContinuingState::from_text(&old_state.to_text()).unwrap();
        let migrated = loaded.resident_passage(&field, &opening).unwrap().unwrap();
        let balance = &migrated.parts().balance;
        assert_eq!(balance.publications, 0);
        assert_eq!(balance.deposition, ExactInterval::point(rat(2, 1)));
        assert_eq!(balance.deposited, ExactInterval::point(rat(2, 1)));
        assert_eq!(balance.published, zero_interval());
        assert_eq!(
            migrated.to_text().lines().next(),
            Some("resident-passage 4")
        );
    }
}
