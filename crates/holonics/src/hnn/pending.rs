//! **The pending ratio: a delayed comparison read at the contemporary constitution.**
//!
//! [definition] A [`PendingRatio`] holds the producing operands only (design (a), "The pending
//! read"; guard 3): the anchor, the lift point `λ` at the cut; a copy of the encoder moment's counts
//! `M` at the cut (never `m̃`, and never a handle to a moment that later ingests extend); a copy of
//! the receiving parametron's active suffix address at the cut (`hnn::receiving::ActiveAddress`,
//! its receiver's `D` letters and the reader of the next ones: the clock's phases, the windings
//! since the aeon's opening and the contacts' site kinds its contact letters read, so every
//! bundle of the epoch's known targets is read from the state at the cut; campaign 2); its
//! [`ReceivingPhases`]; and the commit it was produced at. Every
//! word opens at zero change or, under a declared reception carry, on the resident's carried change
//! held beside the ratio ([`PendingRatio::open_on`]), so the anchor needs no waves. A read ([`PendingRatio::open`])
//! recomputes `m̃ = ⟨M, E_now⟩` and runs the word at the contemporary constitution, `q` included;
//! at compare, the contemporary landmark tree is read at each phase's causal address, the copied
//! suffix after the epoch's earlier targets (the landmark tree, [`PendingRatio::against`]):
//!
//! - `refine` publishes only faces, with no commit flag, so no source is counted twice and `E` is
//!   never mixed across two cuts;
//! - with no intervening deposit a delayed read equals the immediate one exactly; after a deposit
//!   it returns the residual against the emitted face (Lean `HNN/Retention.contemporary_read`, on
//!   the abstract block operator; the concrete-tick bridge is owed in #62);
//! - the producing anchor is a clock reading, not material, and no frozen cut of earlier material.
//!
//! No constructor accepts a material, a word or a face. The guarantee is structural: the fields are
//! private and [`PendingRatio::produce`], the only constructor, takes the anchor's lift point, the
//! moment, the receiving phases and the commit. The doctest shows a face refused where the moment
//! goes (`E0308`, a type mismatch):
//!
//! ```compile_fail,E0308
//! use holonics::hnn::{ActiveAddress, Current, PendingRatio, ReceivingPhases};
//! use holonics::hnn::ratio::Faces;
//! // A face is not the moment a pending ratio is produced from (guard 3).
//! fn from_face(
//!     current: &Current,
//!     faces: &Faces,
//!     address: &ActiveAddress,
//!     phases: &ReceivingPhases,
//! ) -> PendingRatio {
//!     PendingRatio::produce(current, faces, address, phases, 0).unwrap()
//! }
//! ```
//!
//! and it has no lifetime parameter (guard 2):
//!
//! ```compile_fail,E0107
//! fn borrowed(pending: holonics::hnn::PendingRatio<'static>) {}
//! ```

use num_bigint::BigInt;

use crate::compression::landmark::context::{LandmarkFace, Letter};
use crate::hnn::HnnError;
use crate::hnn::chart::Charts;
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::moment::SourceMoment;
use crate::hnn::ratio::Faces;
use crate::hnn::realization::indexed;
use crate::hnn::receiving::{ActiveAddress, ReceivingPhases, Scored};
use crate::hnn::word::{Word, WordOpening};

/// [definition] **A pending ratio**: the producing anchor `λ`, the encoder moment `M`, the active
/// suffix address, the receiving phases and the producing commit. See the module header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingRatio {
    anchor: Vec<BigInt>,
    moment: SourceMoment,
    address: ActiveAddress,
    phases: ReceivingPhases,
    commit: u64,
}

/// [definition] **An epoch's faces at compare**: the combined faces (the tree's at each phase's
/// address plus the wave's) and the tree faces they were formed from.
///
/// [definition; agent-inferred, October 11; the enforcement record §4] **Owner-issued** (G14; Codex's
/// bfc7da55): its fields are crate-private, and it is built only by this pending read, from a wave's
/// faces and the tree faces by the phases' own combination law ([`PendingRatio::against`],
/// [`PendingRatio::against_trees`]), so no caller supplies combined faces of its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Against {
    pub(crate) faces: Faces,
    pub(crate) trees: Vec<LandmarkFace>,
}

impl Against {
    /// The combined faces (the tree's at each phase's address plus the wave's).
    pub fn faces(&self) -> &Faces {
        &self.faces
    }

    /// The tree faces they were formed from.
    pub fn trees(&self) -> &[LandmarkFace] {
        &self.trees
    }
}

impl PendingRatio {
    /// [definition; agent-inferred, October 4] The one arrived ratio's producing operands:
    /// commit, anchor, SourceMoment copy, declaring phases and producing address/reader.
    /// There is no saved material, word or face, and no sequence of prior comparisons.
    pub(crate) fn write_saved(&self, s: &mut String) {
        use crate::hnn::state_text::line;
        line(s, "ratio-commit", [self.commit]);
        line(s, "ratio-anchor", &self.anchor);
        self.moment.write(s);
        self.phases.write_saved(s);
        self.address.write(s);
    }

    pub(crate) fn read_saved<'a>(
        field: &Field,
        prototype: &ActiveAddress,
        next: crate::hnn::state_text::Next<'_, 'a>,
    ) -> Result<Self, HnnError> {
        use crate::hnn::state_text::{counted, keyed, values};
        let commit: Vec<u64> = counted(next("the producing commit")?,
            "ratio-commit", 1, "the producing commit")?;
        let anchor: Vec<BigInt> = values(
            &keyed(next("the producing anchor")?, "ratio-anchor", "the producing anchor")?,
            "the producing anchor",
        )?;
        let current = Current::at(field, anchor)?;
        let moment = SourceMoment::read(field, next("the producing moment")?, next)?;
        let phases = ReceivingPhases::read_saved(field, next("the producing phases")?)?;
        let address = prototype.truncated(phases.depth())?
            .continued(next("the producing address")?, next)?;
        Self::produce(&current, &moment, &address, &phases, commit[0])
    }

    /// **Produce a pending ratio at the cut**: the lift point, a copy of the moment's counts, the
    /// receiver's first `D` letters of the active suffix address, the receiving phases and the
    /// commit. These are operands only. Refused when the address register is shallower than the
    /// receiver's depth.
    pub fn produce(
        current: &Current,
        moment: &SourceMoment,
        address: &ActiveAddress,
        phases: &ReceivingPhases,
        commit: u64,
    ) -> Result<Self, HnnError> {
        Ok(Self {
            anchor: current.lift().to_vec(),
            moment: moment.clone(),
            address: address.truncated(phases.depth())?,
            phases: phases.clone(),
            commit,
        })
    }

    /// The producing anchor `λ`.
    pub fn anchor(&self) -> &[BigInt] {
        &self.anchor
    }

    /// The encoder moment's counts at the cut.
    pub fn moment(&self) -> &SourceMoment {
        &self.moment
    }

    /// The active suffix address at the cut, `D` letters newest first.
    pub fn address(&self) -> &ActiveAddress {
        &self.address
    }

    /// **The epoch's phase addresses** given its known targets
    /// (`hnn::receiving::ActiveAddress::phase`).
    pub fn addresses(&self, known: &[usize]) -> Result<Vec<Vec<Letter>>, HnnError> {
        self.phases.addresses(&self.address, known)
    }

    pub fn phases(&self) -> &ReceivingPhases {
        &self.phases
    }

    /// The commit the ratio was produced at.
    pub fn commit(&self) -> u64 {
        self.commit
    }

    /// The anchor as a lift point of the field.
    pub fn current(&self, field: &Field) -> Result<Current, HnnError> {
        Current::at(field, self.anchor.clone())
    }

    /// **Open the word at the contemporary constitution** on the anchor and the moment's counts,
    /// every solve seeded afresh.
    pub fn open<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
    ) -> Result<Word<'c>, HnnError> {
        self.open_charted(field, constitution, &mut Charts::new())
    }

    /// **Open the word, its solves warm-started from a resident's charts** (the lattice word).
    pub fn open_charted<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        charts: &mut Charts,
    ) -> Result<Word<'c>, HnnError> {
        self.open_on(field, constitution, charts, &WordOpening::Rest)
    }

    /// **Open the word on a reception's opening** ([`Word::open_received`]; the reception carry):
    /// at [`WordOpening::Rest`] exactly [`PendingRatio::open_charted`]. The opening is the resident's
    /// carried change, read beside the pending ratio, never a field of it (guard 3).
    pub fn open_on<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        charts: &mut Charts,
        opening: &WordOpening,
    ) -> Result<Word<'c>, HnnError> {
        Word::open_received(
            field,
            constitution,
            &self.current(field)?,
            &self.moment,
            charts,
            opening,
        )
    }

    /// **The contemporary read**: the word run through its receiving epochs and the wave's faces
    /// read at the receiver's grain, every solve seeded afresh. Returns the word (for its return)
    /// and the faces.
    pub fn read<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
    ) -> Result<(Word<'c>, Faces), HnnError> {
        self.read_charted(field, constitution, &mut Charts::new())
    }

    /// **The contemporary read, warm-started from a resident's charts**: what [`PendingRatio::read`]
    /// returns, each solve refined from the chart its key last left (the charts are replaced by the
    /// refined ones). The receiving epochs' reads each read only their own anchor and run together
    /// (`hnn::realization`). These are the wave's faces; the tree part is added at compare
    /// ([`PendingRatio::against`]).
    pub fn read_charted<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        charts: &mut Charts,
    ) -> Result<(Word<'c>, Faces), HnnError> {
        self.read_on(field, constitution, charts, &WordOpening::Rest)
    }

    /// **The contemporary read on a reception's opening** ([`PendingRatio::open_on`]): what
    /// [`PendingRatio::read_charted`] returns, the word opened on `opening`.
    pub fn read_on<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        charts: &mut Charts,
        opening: &WordOpening,
    ) -> Result<(Word<'c>, Faces), HnnError> {
        let current = self.current(field)?;
        let mut word = self.open_on(field, constitution, charts, opening)?;
        let anchors = word.forward(&self.phases)?;
        let reads = indexed(anchors.len(), |j| {
            self.phases.read(field, constitution, &current, &anchors[j])
        })?;
        Ok((word, Faces::of_reads(&reads, self.phases.grain())?))
    }

    /// [definition; agent-inferred, October 12; the ring columns record §5] **The contemporary read with
    /// the ring population riding its Word** ([`crate::hnn::word::variation::ring::RingRun`]): what
    /// [`PendingRatio::read_on`] returns, and, where `rings` and the Word's operands are exact and
    /// unsplit, the ring population opened on `constitution` at the unrun Word, so that its return
    /// carries the rings' forward returns. On a lattice Word it is exactly [`PendingRatio::read_on`]:
    /// the straight-through lattice return is its own scope.
    pub(crate) fn read_riding<'c>(
        &self,
        field: &'c Field,
        constitution: &crate::hnn::constitution::Constitution,
        charts: &mut Charts,
        opening: &WordOpening,
        rings: bool,
    ) -> Result<(Word<'c>, Faces), HnnError> {
        let current = self.current(field)?;
        let mut word = self.open_on(field, constitution, charts, opening)?;
        if rings && crate::hnn::word::variation::ring::RingRun::admits(&word) {
            let run = crate::hnn::word::variation::ring::RingRun::open(
                &word,
                constitution,
                &self.phases,
                &current,
                &opening.support(field),
            )?;
            word.with_ring_run(run)?;
        }
        let anchors = word.forward(&self.phases)?;
        let reads = indexed(anchors.len(), |j| {
            self.phases.read(field, constitution, &current, &anchors[j])
        })?;
        Ok((word, Faces::of_reads(&reads, self.phases.grain())?))
    }

    /// [definition; agent-inferred, October 10; the LibriSpeech record §9] **The recorded read on a
    /// reception's opening**: [`PendingRatio::read_on`] with a recording at the source ring
    /// ([`Word::open_received_recorded`], [`Word::forward_recorded`]): the Word's ticks consume the wave's
    /// amplitudes from `from` on, and the faces are read from its anchors as the plain read reads them.
    #[allow(clippy::too_many_arguments)]
    pub fn read_recorded_on<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: crate::hnn::word::RecordingOpening<'_>,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
    ) -> Result<(Word<'c>, Faces), HnnError> {
        self.read_recorded_riding(field, constitution, None, charts, opening, recording, wave, from, None)
    }

    /// [definition; agent-inferred, October 12; the ring columns record §5f] **The recorded read with the
    /// ring population riding its Word** where `riding` names the producing constitution
    /// ([`crate::hnn::word::variation::ring::RingRun`], the recorded ring's material excluded): what
    /// [`PendingRatio::read_recorded_on`] returns, and its Word's return is built forward
    /// ([`crate::hnn::port`]'s recorded return), since a recorded Word has no reverse.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn read_recorded_riding<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        riding: Option<&crate::hnn::constitution::Constitution>,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: crate::hnn::word::RecordingOpening<'_>,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
        prepared: Option<&mut crate::hnn::propagation::PreparedOperands>,
    ) -> Result<(Word<'c>, Faces), HnnError> {
        let current = self.current(field)?;
        let mut word = Word::open_received_recorded_prepared(
            field,
            constitution,
            &current,
            &self.moment,
            charts,
            opening,
            recording,
            prepared,
        )?;
        if let Some(theta) = riding
            && crate::hnn::word::variation::ring::RingRun::admits(&word)
        {
            let run = crate::hnn::word::variation::ring::RingRun::open(
                &word,
                theta,
                &self.phases,
                &current,
                &opening.support(field),
            )?;
            word.with_ring_run(run)?;
        }
        let anchors = word.forward_recorded(&self.phases, wave, from)?;
        let reads = indexed(anchors.len(), |j| {
            self.phases.read(field, constitution, &current, &anchors[j])
        })?;
        Ok((word, Faces::of_reads(&reads, self.phases.grain())?))
    }

    /// The contemporary tree faces at each phase's causal address given the epoch's known targets:
    /// what [`PendingRatio::against`] adds to the wave (read-only).
    pub(crate) fn tree_faces(
        &self,
        constitution: &impl ConstitutionRead,
        known: &[usize],
    ) -> Result<Vec<crate::compression::landmark::context::LandmarkFace>, HnnError> {
        self.phases.tree_faces(constitution, &self.address, known)
    }

    /// **The epoch's faces at compare** (module header; the landmark tree): the contemporary tree
    /// read at each phase's causal address given the epoch's known targets, added to the wave's
    /// faces. At a compare every target is known; at a release none is, and every phase reads the
    /// address where the epoch opens (`hnn::receiving::ActiveAddress::phase`).
    pub fn against(
        &self,
        constitution: &impl ConstitutionRead,
        wave: &Faces,
        known: &[usize],
    ) -> Result<Against, HnnError> {
        let trees = self.phases.tree_faces(constitution, &self.address, known)?;
        Ok(Against {
            faces: self.phases.combine(wave, &trees)?,
            trees,
        })
    }

    /// **The epoch's faces at compare from a device's tree faces**: [`PendingRatio::against`] with
    /// the tree faces a device read at each phase's causal address, combined with the wave's by the
    /// phases' own law. Refused unless one tree face per receiving phase.
    pub fn against_trees(&self, wave: &Faces, trees: Vec<LandmarkFace>) -> Result<Against, HnnError> {
        Ok(Against {
            faces: self.phases.combine(wave, &trees)?,
            trees,
        })
    }

    /// **The epoch scored by the receiver's population** (ruling A, THE_REBUILD U1,
    /// `hnn::receiving::score`): the contemporary population weighs the tree's faces against the
    /// combined faces at the targets by the families' likelihoods, each phase's code length under
    /// it, and the steps its deposit applies. Refused when the constitution carries no population on
    /// the receiving ring.
    pub fn scored(
        &self,
        constitution: &impl ConstitutionRead,
        against: &Against,
        targets: &[usize],
    ) -> Result<Scored, HnnError> {
        let ring = self.phases.ring();
        let population = constitution
            .population(ring)
            .ok_or(HnnError::MissingReceivingMap { ring })?;
        crate::hnn::receiving::score(population, ring, &against.faces, &against.trees, targets)
    }

    /// **The contemporary read against targets**: the wave's read ([`PendingRatio::read_charted`])
    /// and the combined faces at the targets' addresses ([`PendingRatio::against`]).
    pub fn read_against<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        charts: &mut Charts,
        targets: &[usize],
    ) -> Result<(Word<'c>, Against), HnnError> {
        self.read_against_on(field, constitution, charts, targets, &WordOpening::Rest)
    }

    /// The contemporary read against targets on a reception's opening ([`PendingRatio::read_on`]).
    pub fn read_against_on<'c>(
        &self,
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        charts: &mut Charts,
        targets: &[usize],
        opening: &WordOpening,
    ) -> Result<(Word<'c>, Against), HnnError> {
        let (word, wave) = self.read_on(field, constitution, charts, opening)?;
        let against = self.against(constitution, &wave, targets)?;
        Ok((word, against))
    }

    /// The pending ratio's exact bits: the anchor's integers, the moment's dense code and the
    /// active suffix address.
    pub fn bits(&self) -> u64 {
        self.anchor.iter().map(|x| x.bits() + 1).sum::<u64>()
            + self.moment.dense_bits()
            + self.address.bits(self.moment.alphabet())
    }
}
