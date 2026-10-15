//! [definition; agent-inferred, October 15] The whole resident passage, completed and in-flight formats.
//!
//! Retain exactly the operands admitted future actions may read: the lift, optional one open
//! moment, aeon, first-law balance, charts, address including held contact-site kinds,
//! admitted declaring phases, handle counter and the one arrived comparison/opening with its
//! target phases (version 3, October 10: the prior certificate reads its phase excess against
//! them; a version 2 passage is refused, not upgraded). Version 4 (October 10): the aeon carries
//! its contiguous encoded suffix since its last forward-only residual (the departure record §15, B0);
//! a version 3 passage is refused, not upgraded. Version 5 (October 12, M7): a resident holding a
//! recording saves its continuing point (the recording carry's ring, coordinate, clock, port lattice,
//! state and remainders) and its arrival's recorded passage (the recording opening, the pressure one
//! Word consumed and the producing end carry); the carries' resonator operands are not saved but rebuilt
//! at the restored constitution, current and charts, as the next recorded Word builds them. A version 4
//! passage is refused, not upgraded.
//! Version 6 retains the count of actual committed generated arrivals. At a completed boundary
//! (no pending decision or staged deposition), this count is the complete persistent self-echo
//! guard: the next comparison still requires an actual returned consequence. A remount reissues
//! its source handle under its own occurrence; no old pending/staged authority is restored.
//! Version 5 omitted that guard and is refused rather than interpreted as zero generated arrivals.
//! Arrived is a bounded contemporary operand, not a history or a frozen material cut.
//! Immediate close, or ingest then close without another compare, may read it.
//! Versions 10–13 add a cell-free receiving chart, all current source moments and
//! pending operands. One staged comparison is stored as its native request and
//! actual target; cold mount rederives that comparison against the SAME present
//! material, with a fresh issuer. The old handle/Deposit never becomes authority.
//! Versions 6–9 remain the current writers for the narrower completed shape.
//!
//! An unversioned passage cannot reconstruct omitted arrived operands or held kinds and is
//! refused at mount. Constitution-only states remain a narrower remount. No legacy passage
//! decoder, inferred empty Arrived or borrowed live predecessor is admitted.

use super::*;
mod handles;
use crate::aeon::{CodeObservation, EnclosedBalance, ObservedBalance};
use crate::hnn::constitution::{ContinuingState, Lattice};
use crate::hnn::state_text::{Next, counted, keyed, refused, value, values};

impl Resident {
    /// Save the complete admitted current, including ordinary pending reads and
    /// one contemporary staged comparison. Cold staging rederives its arithmetic
    /// under a fresh issuer; no old Deposit or producing material is restored.
    /// Participating World, held differential and unsupported located charts
    /// retain their explicit complete-state refusals.
    pub fn continuing_state(&self, ring: usize) -> Result<ContinuingState, HnnError> {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.resident_state", None);
        if let Some(carry) = &self.carried {
            crate::hnn::constitution::migration_profile::Span::rats("capture.held", "storage", carry.change.storage.iter().flatten());
            crate::hnn::constitution::migration_profile::Span::rats("capture.held", "states", carry.change.states.iter().flat_map(|s| s.iter().flatten()));
        }
        // A held recording saves its continuing point (version 5).
        if self.folded.is_none() { self.admit_recorded_current()?; }
        if self.arrived.as_ref().is_some_and(|arrived| arrived.comparison.is_paired()) {
            return refused("a paired face arrival whose complete passage serialization is not admitted");
        }
        if self.staged.len() > 1 {
            return refused("one current staged comparison per capture; stale staged authority must be resolved");
        }
        for (id,slot) in &self.staged {
            self.issuer.admit(id)?;
            self.arrived.as_ref().ok_or(HnnError::ContinuingState {what:"the current staged arrival"})?.comparison.binds(*id)?;
            if !slot.deposit.produced_on(&self.constitution) || slot.capture_resume.is_none() || slot.deposit.capture_target().is_none() {
                return refused("a staged capture requires its contemporary native comparison operands");
            }
        }
        if self.issuer.count() == u64::MAX {
            return refused("an exhausted resident handle counter");
        }
        let mut s = String::new();
        let observational = self.ledger.has_observations();
        let extended = self.receiving_chart.is_some() || !self.pending.is_empty() || !self.staged.is_empty() || self.moments.len()>1;
        // A folded passage declares its additional current explicitly. The
        // nonfolded 6/7 writers remain current formats, not inferred fold data.
        line(&mut s, "resident-passage", [match (self.folded.is_some(), observational) {
            (false, false) => if extended {10} else {6}, (false, true) => if extended {11} else {7},
            (true, false) => if extended {12} else {8}, (true, true) => if extended {13} else {9},
        }]);
        line(&mut s, "opens", [match self.opens {
            Opens::AtRest => "rest",
            Opens::OnMotion => "motion",
        }]);
        line(&mut s, "admitted", [self.admitted.len()]);
        for phases in &self.admitted {
            phases.write_saved(&mut s);
        }
        line(&mut s, "lift", self.current.lift());
        line(&mut s, "handle-counter", [self.issuer.count()]);
        line(&mut s, "generated-arrivals", [self.generated]);
        line(&mut s, "released-bits", [self.released_bits]);
        if extended {
            line(&mut s,"moment-slots",[self.moments.len()]);
            for (id,moment) in &self.moments {line(&mut s,"moment-slot",[id.number()]);moment.write(&mut s);}
        } else {
            match self.moments.iter().next() {
                None=>line(&mut s,"moment-slot",["-".to_owned()]),
                Some((id,moment))=>{line(&mut s,"moment-slot",[id.number().to_string()]);moment.write(&mut s);}
            }
        }
        s += &format!("aeon {} {} {} {} {}\n",
            u8::from(self.aeon.awaiting), u8::from(self.aeon.keys_admitted),
            self.aeon.cells, self.aeon.closed, self.aeon.contiguous);
        line(&mut s, "aeon-opening", &self.aeon.opening);
        if observational {
            write_observed_balance(&mut s, &self.ledger.observed_balance());
        } else {
            write_balance(&mut s, self.ledger.balance());
        }
        self.charts.write(&mut s);
        self.address.write(&mut s);
        match &self.arrived {
            None => line(&mut s, "arrived", ["none"]),
            Some(arrived) => {
                line(&mut s, "arrived", ["some"]);
                let comparison = &arrived.comparison;
                comparison.ratio().write_saved(&mut s);
                line(&mut s, "targets", comparison.targets());
                line(&mut s, "target-branch", [&comparison.anchors().branch]);
                line(&mut s, "target-phases", &comparison.anchors().phases);
                write_opening(&mut s, &arrived.opening);
                write_recorded_passage(&mut s, arrived.recorded.as_ref());
            }
        }
        write_recording(&mut s, "recording", self.recording.as_ref());
        if extended {
            line(&mut s,"receiving-chart",[if self.receiving_chart.is_some() {"some"} else {"none"}]);
            if let Some(chart)=&self.receiving_chart {chart.write_passage(&mut s,&self.field)?;}
            line(&mut s,"pending-slots",[self.pending.len()]);
            for (id,slot) in &self.pending {line(&mut s,"pending-slot",[id.number()]);handles::write_slot(&mut s,slot,&self.field)?;}
            line(&mut s,"staged-slots",[self.staged.len()]);
            for (id,slot) in &self.staged {
                line(&mut s,"staged-slot",[id.number(),slot.deposit.requested_for().ok_or(HnnError::ContinuingState{what:"a staged comparison request"})?.number()]);
                line(&mut s,"staged-policy",slot.consolidation.as_ref().map_or_else(Vec::new,|w|w.capture_signature()));
                slot.deposit.capture_target().expect("admitted target").write_passage(&mut s,&self.field)?;
                handles::write_slot(&mut s,slot.capture_resume.as_ref().expect("admitted current operands"),&self.field)?;
            }
        }
        if let Some(memory) = &self.folded { memory.write(self, &mut s)?; }
        Ok(self.constitution.continuing_state(ring)?
            .with_carry(self.carried.clone()).with_passage(Some(s)))
    }

    /// Bootstrap from saved declaring phases and saved lift, before mounting at contemporary
    /// material. Re-declaring observability there could refuse a legitimately continued rank.
    pub(super) fn passage_opening(
        field: &Field,
        text: &str,
    ) -> Result<(Current, Vec<ReceivingPhases>, Opens), HnnError> {
        let mut lines = text.lines();
        let mut next = |what: &'static str| lines.next().ok_or(HnnError::ContinuingState { what });
        read_opening(field, &mut next).map(|(current, admitted, opens, _)| (current, admitted, opens))
    }

    /// Restore only after all saved operands have been read and checked. The resident is owned
    /// privately throughout this method; an error publishes no partially restored resident.
    pub(super) fn with_passage(mut self, reference: &Reference, text: &str) -> Result<Self, HnnError> {
        let field = self.field.clone();
        let mut lines = text.lines();
        let mut next = |what: &'static str| lines.next().ok_or(HnnError::ContinuingState { what });
        let (current, admitted, opens, version) = read_opening(&field, &mut next)?;
        let extended=version>=10;
        let version=if extended {version-4} else {version};
        if opens != self.opens {
            return refused("the saved passage against the declared reception");
        }
        let counter: Vec<u64> = counted(next("the handle counter")?,
            "handle-counter", 1, "the handle counter")?;
        if counter[0] == u64::MAX {
            return refused("an exhausted resident handle counter");
        }
        let generated: Vec<u64> = counted(next("the generated-arrival guard")?,
            "generated-arrivals", 1, "the generated-arrival guard")?;
        let released: Vec<u64> = counted(next("the released-bit reading")?,
            "released-bits", 1, "the released-bit reading")?;
        // Counts are retained, authority is issued by the new occurrence only.
        let issuer = Issuer::remounted(counter[0], self.issuer.trust())?;
        let moment_count=if extended {counted::<usize>(next("moment slots")?,"moment-slots",1,"moment slots")?[0]} else {1};
        let mut moments=BTreeMap::new();let mut active_numbers=BTreeSet::new();
        for _ in 0..moment_count {
            let slot=keyed(next("the open moment slot")?,"moment-slot","the open moment slot")?;
            match slot.as_slice() {
                ["-"] if !extended=>{},
                [id]=>{
                    let number=value(Some(id),"the open moment handle")?;
                    if number==0 || number>counter[0] || !active_numbers.insert(number) {return refused("unique current moment handles against their counter");}
                    let id:MomentId=issuer.restored(number)?;
                    moments.insert(id,SourceMoment::read(&field,next("the moment")?,&mut next)?);
                }
                _=>return refused("the open moment slot"),
            }
        }
        let aeon: Vec<u64> = counted(next("the aeon")?, "aeon", 5, "the aeon")?;
        if aeon[0] > 1 || aeon[1] > 1 {
            return refused("the aeon");
        }
        let opening: Vec<BigInt> = values(
            &keyed(next("the aeon's opening")?, "aeon-opening", "the aeon's opening")?,
            "the aeon's opening",
        )?;
        Current::at(&field, opening.clone())?;
        let balance = read_balance(&mut next)?;
        let ledger = if version == 7 || version == 9 {
            EnclosedLedger::resumed_observed(read_observed_balance(balance, &mut next)?)
        } else {
            EnclosedLedger::resumed(balance)
        };
        let charts = Charts::read(next("the charts")?, &mut next)?;
        let address = self.address.clone()
            .continued(next("the address register")?, &mut next)?;
        // A restored recording carry's resonator operands: the ones the next recorded Word opens with at
        // the restored constitution, current and charts, its recorded ring on the exact law as a bound
        // recording runs it (`Word::open_received_recorded`, `Operands::exact_resonator`).
        let restored_current = current.clone();
        let operands_for = |ring: usize| -> Result<crate::hnn::ring::ResonatorOperands, HnnError> {
            crate::hnn::propagation::Operands::at_cut_charted(
                &field,
                &self.constitution,
                &restored_current,
                &mut charts.clone(),
            )?
            .exact_resonator(ring)
            .cloned()
        };
        let arrived = match keyed(next("the arrived operand")?, "arrived", "the arrived operand")?.as_slice() {
            ["none"] => None,
            ["some"] => {
                let ratio = PendingRatio::read_saved(&field, &address, &mut next)?;
                if ratio.commit() > self.constitution.commit() {
                    return refused("the producing commit past the saved constitution");
                }
                let targets: Vec<usize> = values(
                    &keyed(next("the arrived targets")?, "targets", "the arrived targets")?,
                    "the arrived targets",
                )?;
                if targets.len() != ratio.phases().aperture()
                    || targets.iter().any(|&target| target >= field.alphabet())
                {
                    return refused("the arrived targets against their aperture and alphabet");
                }
                let branch: BigInt = value(
                    keyed(next("the arrived targets' branch")?, "target-branch", "the arrived targets' branch")?
                        .first(),
                    "the arrived targets' branch",
                )?;
                let phases: Vec<Rat> = values(
                    &keyed(next("the arrived target phases")?, "target-phases", "the arrived target phases")?,
                    "the arrived target phases",
                )?;
                if phases.len() != targets.len() {
                    return refused("the arrived target phases against their targets");
                }
                let anchors = TargetPhases { branch, phases };
                let opening = read_word_opening(&field, &mut next)?;
                let recorded = read_recorded_passage(&mut next, &operands_for)?;
                Some(Arrived {
                    comparison: ArrivedComparison::restored(ratio, targets, anchors),
                    opening,
                    recorded,
                })
            }
            _ => return refused("the arrived operand"),
        };
        let recording = read_recording(&mut next, "recording", &operands_for)?;
        let receiving_chart=if extended {
            match keyed(next("the receiving chart")?,"receiving-chart","the receiving chart")?.as_slice() {
                ["none"]=>None,
                ["some"]=>{let chart=Encoded::read_passage(&field,&mut next)?;self.admit_receiving_chart(&chart)?;Some(chart)},
                _=>return refused("the receiving chart"),
            }
        } else {None};
        let mut pending=BTreeMap::new();let mut staged_capture=None;
        if extended {
            let count=counted::<usize>(next("pending slots")?,"pending-slots",1,"pending slots")?[0];
            if count>reference.pending_capacity {return refused("saved pending slots against declared capacity");}
            for _ in 0..count {
                let number=counted::<u64>(next("pending slot")?,"pending-slot",1,"pending slot")?[0];
                if number==0 || number>counter[0] || !active_numbers.insert(number) {return refused("unique saved handle identities");}
                let id:PendingId=issuer.restored(number)?;
                let slot=handles::read_slot(&field,&address,&issuer,id,&mut next,&operands_for)?;
                if slot.ratio.commit()>self.constitution.commit(){return refused("a pending producer past its current material");}
                pending.insert(id,slot);
            }
            let count=counted::<usize>(next("staged slots")?,"staged-slots",1,"staged slots")?[0];
            if count>1 {return refused("one current staged comparison in a capture");}
            if count==1 {
                let ids:Vec<u64>=counted(next("staged slot")?,"staged-slot",2,"staged slot")?;
                if ids[0]==0 || ids[0]>counter[0] || !active_numbers.insert(ids[0]) || ids[1]==0 || ids[1]>=ids[0] || active_numbers.contains(&ids[1]) {return refused("the saved current staged/request identities");}
                let policy:Vec<u64>=values(&keyed(next("staged policy")?,"staged-policy","staged policy")?,"staged policy")?;
                if policy!=reference.consolidation.as_ref().map_or_else(Vec::new,|c|c.capture_signature()){return refused("the captured comparison's consolidation declaration");}
                let target=Encoded::read_passage(&field,&mut next)?;
                let id:PendingId=issuer.restored(ids[1])?;
                let resume=handles::read_slot(&field,&address,&issuer,id,&mut next,&operands_for)?;
                if resume.ratio.commit()!=self.constitution.commit(){return refused("a staged capture uses its contemporary producing material");}
                staged_capture=Some((id,resume,target));
            }
        }
        if arrived.as_ref().is_some_and(|arrived| arrived.recorded.is_some()) && recording.is_none() {
            return refused("a recorded arrival without the recording it continued");
        }
        self.current = current;
        self.moments = moments;
        self.pending = pending;
        self.issuer = issuer;
        self.generated = generated[0];
        self.released_bits = released[0];
        self.aeon = AeonState {
            awaiting: aeon[0] == 1, keys_admitted: aeon[1] == 1,
            opening, cells: aeon[2], closed: aeon[3], contiguous: aeon[4],
        };
        self.ledger = ledger;
        self.charts = charts;
        self.address = address;
        self.admitted = admitted;
        self.arrived = arrived;
        self.recording = recording;
        self.receiving_chart = receiving_chart;
        if version == 8 || version == 9 {
            self.folded = folding::NativeBoundaryMemory::read(&self, &mut next)?;
            if self.folded.is_none() { return refused("a folded passage carries its explicit current"); }
        }
        if let Some((id,resume,target))=staged_capture {
            let saved_ledger=self.ledger.clone();let saved_charts=self.charts.clone();let saved_tally=self.tally.clone();
            let saved_arrived=self.arrived.clone().ok_or(HnnError::ContinuingState{what:"a staged capture keeps its actual arrival"})?;
            self.pending.insert(id,resume);
            reference.compare(&mut self,id,&target)?;
            if self.charts!=saved_charts || self.arrived.as_ref().is_none_or(|a|a.comparison.targets()!=saved_arrived.comparison.targets() || a.comparison.anchors()!=saved_arrived.comparison.anchors()) {
                return refused("a cold staged comparison rejoins its saved producing charts and actual target phases");
            }
            // Comparison arithmetic was re-derived, not a second actual arrival.
            self.ledger=saved_ledger;self.tally=saved_tally;
        }
        if next("the passage's end").is_ok() {
            return refused("the passage's end");
        }
        Ok(self)
    }
}

fn read_opening<'a>(
    field: &Field,
    next: Next<'_, 'a>,
) -> Result<(Current, Vec<ReceivingPhases>, Opens, u64), HnnError> {
    let version: Vec<u64> = counted(next("the resident passage version")?,
        "resident-passage", 1, "the resident passage version")?;
    if !matches!(version[0], 6..=13) {
        return refused("the resident passage version (current completed or in-flight schema)");
    }
    let opens = match keyed(next("the declared opening")?, "opens", "the declared opening")?.as_slice() {
        ["rest"] => Opens::AtRest,
        ["motion"] => Opens::OnMotion,
        _ => return refused("the declared opening"),
    };
    let count: Vec<usize> = counted(next("the admitted family")?,
        "admitted", 1, "the admitted family")?;
    let admitted = (0..count[0]).map(|_| {
        let phases = ReceivingPhases::read_saved(field, next("an admitted receiver")?)?;
        if !phases.is_declared_restriction(field)? {
            return refused("the saved admitted family against its field's declaration");
        }
        Ok(phases)
    }).collect::<Result<Vec<_>, HnnError>>()?;
    let lift: Vec<BigInt> = values(
        &keyed(next("the lift point")?, "lift", "the lift point")?, "the lift point",
    )?;
    Ok((Current::at(field, lift)?, admitted, opens, version[0]))
}

fn write_opening(s: &mut String, opening: &WordOpening) {
    match opening {
        WordOpening::Rest => line(s, "arrived-opening", ["rest"]),
        WordOpening::Received { carry, absorption } => {
            line(s, "arrived-opening", [match absorption {
                Absorption::Nothing => "nothing",
                Absorption::Complete => "complete",
            }]);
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

/// A recording carry's saved lines under `key`: `none`, or its ring, coordinate, clock and port lattice
/// (`-`: the exact law), then its state and its remainders.
fn write_recording(s: &mut String, key: &str, carry: Option<&crate::hnn::word::RecordingCarry>) {
    let Some(carry) = carry else {
        line(s, key, ["none"]);
        return;
    };
    line(s, key, [
        carry.ring().to_string(),
        carry.coordinate().to_string(),
        carry.ticks().to_string(),
        carry.lattice().map_or_else(|| "-".to_string(), |lattice| lattice.exponent().to_string()),
    ]);
    let [u, w] = carry.state();
    line(s, "recording-displacement", u);
    line(s, "recording-velocity", w);
    let remainders = carry.remainders();
    line(s, "recording-rate-remainder", &remainders.rate);
    line(s, "recording-displacement-remainder", &remainders.state[0]);
    line(s, "recording-velocity-remainder", &remainders.state[1]);
}

fn read_recording<'a>(
    next: Next<'_, 'a>,
    key: &'static str,
    operands_for: &dyn Fn(usize) -> Result<crate::hnn::ring::ResonatorOperands, HnnError>,
) -> Result<Option<crate::hnn::word::RecordingCarry>, HnnError> {
    let what = "a saved recording carry";
    let words = keyed(next(what)?, key, what)?;
    let (ring, coordinate, ticks, lattice) = match words.as_slice() {
        ["none"] => return Ok(None),
        [ring, coordinate, ticks, lattice] => (
            value::<usize>(Some(ring), what)?,
            value::<usize>(Some(coordinate), what)?,
            value::<usize>(Some(ticks), what)?,
            match *lattice {
                "-" => None,
                exponent => Some(Lattice::new(value::<u32>(Some(&exponent), what)?)),
            },
        ),
        _ => return refused(what),
    };
    let mut row = |key: &'static str| -> Result<Vec<Rat>, HnnError> {
        values(&keyed(next(what)?, key, what)?, what)
    };
    let state = [row("recording-displacement")?, row("recording-velocity")?];
    let remainders = crate::hnn::ring::ResonatorRemainders {
        rate: row("recording-rate-remainder")?,
        state: [row("recording-displacement-remainder")?, row("recording-velocity-remainder")?],
    };
    let operands = operands_for(ring)?;
    let width = operands.width();
    if coordinate >= width
        || state.iter().chain(&remainders.state).chain([&remainders.rate]).any(|v| v.len() != width)
    {
        return refused("a saved recording carry against its ring's width");
    }
    Ok(Some(crate::hnn::word::RecordingCarry::restored(
        ring, coordinate, ticks, lattice, operands, state, remainders,
    )))
}

/// An arrival's recorded passage: `none`, or its opening (`bind` with its declaration, or `continue`
/// followed by the carry it continued), the pressure one Word consumed with its port's admittance and
/// hop, and the producing end carry.
fn write_recorded_passage(s: &mut String, passage: Option<&RecordedPassage>) {
    let Some(passage) = passage else {
        line(s, "arrived-recorded", ["none"]);
        return;
    };
    match &passage.opening {
        RecordedOpening::Bind(bind) => line(s, "arrived-recorded", [
            "bind".to_string(),
            bind.ring.to_string(),
            bind.coordinate.to_string(),
            bind.lattice.map_or_else(|| "-".to_string(), |lattice| lattice.exponent().to_string()),
        ]),
        RecordedOpening::Continue(carry) => {
            line(s, "arrived-recorded", ["continue"]);
            write_recording(s, "arrived-recording-opening", Some(carry));
        }
    }
    line(s, "arrived-pressure", [passage.pressure.admittance(), passage.pressure.hop()]);
    line(s, "arrived-pressure-samples", passage.pressure.samples());
    write_recording(s, "arrived-recording-end", Some(&passage.end));
}

fn read_recorded_passage<'a>(
    next: Next<'_, 'a>,
    operands_for: &dyn Fn(usize) -> Result<crate::hnn::ring::ResonatorOperands, HnnError>,
) -> Result<Option<RecordedPassage>, HnnError> {
    let what = "an arrival's recorded passage";
    let words = keyed(next(what)?, "arrived-recorded", what)?;
    let opening = match words.as_slice() {
        ["none"] => return Ok(None),
        ["bind", ring, coordinate, lattice] => RecordedOpening::Bind(RecordingDeclaration {
            ring: value(Some(ring), what)?,
            coordinate: value(Some(coordinate), what)?,
            lattice: match *lattice {
                "-" => None,
                exponent => Some(Lattice::new(value::<u32>(Some(&exponent), what)?)),
            },
        }),
        ["continue"] => RecordedOpening::Continue(
            read_recording(next, "arrived-recording-opening", operands_for)?
                .ok_or(HnnError::ContinuingState { what })?,
        ),
        _ => return refused(what),
    };
    let port: Vec<Rat> = values(&keyed(next(what)?, "arrived-pressure", what)?, what)?;
    let [admittance, hop] = <[Rat; 2]>::try_from(port).map_err(|_| HnnError::ContinuingState { what })?;
    let samples: Vec<Rat> = values(&keyed(next(what)?, "arrived-pressure-samples", what)?, what)?;
    let pressure = crate::hnn::wave::MatchedWave::new(admittance, hop, samples)?;
    let end = read_recording(next, "arrived-recording-end", operands_for)?
        .ok_or(HnnError::ContinuingState { what })?;
    Ok(Some(RecordedPassage { opening, pressure, end }))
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

/// The first law's balance of the aeon in progress: `ledger exchanges depositions arrivals cells
/// widening`, then its enclosures `exchange`, `deposition`, `opening`, `closing`, `arrived`, each
/// `lower upper` (or `-` before any reading).
fn write_balance(s: &mut String, balance: &EnclosedBalance) {
    *s += &format!(
        "ledger {} {} {} {} {}\n",
        balance.exchanges, balance.depositions, balance.arrivals, balance.cells, balance.widening
    );
    write_interval(s, "exchange", Some(&balance.exchange));
    write_interval(s, "deposition", Some(&balance.deposition));
    write_interval(s, "opening", balance.opening.as_ref());
    write_interval(s, "closing", balance.closing.as_ref());
    write_interval(s, "arrived", Some(&balance.arrived));
}

/// Version 7 saves missing attribution explicitly; no legacy default supplies a score.
fn write_observed_balance(s: &mut String, balance: &ObservedBalance) {
    write_balance(s, balance.measured());
    line(s, "observed-attribution", [balance.missing_depositions(), u64::from(balance.inherited_gap()), balance.unattributed_steps()]);
    let (kind, last) = match balance.observation() {
        CodeObservation::NeverRead => ("never", None),
        CodeObservation::Read(at) => ("read", Some(at)),
        CodeObservation::Unread { last_observed } => ("unread", last_observed.as_ref()),
    };
    line(s, "code-observation", [kind]);
    write_interval(s, "observed-code", last);
    write_interval(s, "unattributed-code", balance.unattributed());
}

fn read_observed_balance<'a>(measured: EnclosedBalance, next: Next<'_, 'a>) -> Result<ObservedBalance, HnnError> {
    let what = "the explicit code observation and missing attribution";
    let counts: Vec<u64> = counted(next(what)?, "observed-attribution", 3, what)?;
    if counts[1] > 1 { return refused(what); }
    let kind = keyed(next(what)?, "code-observation", what)?;
    let last = read_interval(next(what)?, "observed-code", what)?;
    let observation = match (kind.as_slice(), last) {
        (["never"], None) => CodeObservation::NeverRead,
        (["read"], Some(at)) => CodeObservation::Read(at),
        (["unread"], last_observed) => CodeObservation::Unread { last_observed },
        _ => return refused(what),
    };
    let unattributed = read_interval(next(what)?, "unattributed-code", what)?;
    ObservedBalance::continued(measured, observation, counts[0], counts[1] == 1, unattributed, counts[2])
        .ok_or(HnnError::ContinuingState { what })
}

fn read_interval(line: &str, key: &str, what: &'static str) -> Result<Option<ExactInterval>, HnnError> {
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

fn read_balance<'a>(next: Next<'_, 'a>) -> Result<EnclosedBalance, HnnError> {
    let what = "the first law's balance";
    let words = keyed(next(what)?, "ledger", what)?;
    let [exchanges, depositions, arrivals, cells, widening] = words[..] else {
        return refused(what);
    };
    let whole = |interval: Option<ExactInterval>| interval.ok_or(HnnError::ContinuingState { what });
    Ok(EnclosedBalance {
        exchanges: value(Some(&exchanges), what)?,
        depositions: value(Some(&depositions), what)?,
        arrivals: value(Some(&arrivals), what)?,
        cells: value(Some(&cells), what)?,
        widening: value(Some(&widening), what)?,
        exchange: whole(read_interval(next(what)?, "exchange", what)?)?,
        deposition: whole(read_interval(next(what)?, "deposition", what)?)?,
        opening: read_interval(next(what)?, "opening", what)?,
        closing: read_interval(next(what)?, "closing", what)?,
        arrived: whole(read_interval(next(what)?, "arrived", what)?)?,
    })
}
