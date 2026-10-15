//! **The execution port: the verbs every backend implements, and the word's return.**
//!
//! [definition] [`ExecutionPort`] is the trait the host reference ([`crate::hnn::Reference`]) and,
//! in step 5, the CUDA and Apple backends implement (design (c)). Its resident owns the field, the
//! lift point, the open moments, the open pending ratios and the staged deposits; the caller holds
//! only handles ([`MomentId`], [`PendingId`], [`StagedId`], [`Handle`]). `refine` and `release`
//! borrow a pending ratio; `compare` and `deposit` consume their handle when they succeed (a
//! refusal leaves it open and the resident as it was, except a budget refusal past every
//! forgetting, which consumes the refused deposit), and `discard` consumes it; `close_aeon` carries every open handle or refuses
//! it (a pending ratio with its separator, a staged deposit with the released loci it reaches).
//!
//! [definition] **Every method returns the owner's [`InteractionReturn`]** (design addition 6,
//! review F1), with the six components #73 requires: the forward field, the complete geometry and
//! feature pullback, the material return, the source order, the receiving phase and the receipt
//! ([`PortReceipt`]). A component a method does not produce is a declared
//! [`Component::Absent`] with its reason, never a default value.
//!
//! | Method | Forward | Pullback | Material return | Source order | Receiving phase | Receipt |
//! |---|---|---|---|---|---|---|
//! | `ingest` | the moment extended; `λ` stepped | absent | absent | the lift, `n` | absent | cells, moment bits against `n*`, the carry-out |
//! | `locate_keys` | the fibres per ring, from the crib that closed the aeon | absent (discrete; the key covector is a reading) | the published ring clocks ([`Clock`] at the boundary, winding kept; none where a ring fell back) | the crib's edges | absent | fibres, orbits, failing loops, work |
//! | `refine` | the wave's faces (the tree part needs each phase's address, read at compare) | absent (forward only) | absent | the moment's lift | the binding read | ticks, balances (each with its residual and certified bound), diamond, the released change, the charts' certificates, the released remainders |
//! | `compare` | the [`HolonRatio`] on the combined faces (the tree's at each phase's causal address plus the wave's) | the complete [`Pullback`] | a [`Deposit`] (its landmark steps included) | the anchor's | the pending binding | KL, excess, winding, residual, loci, the return's released remainders, the tree face alone's code lengths |
//! | `deposit` | the successor constitution | absent | the applied [`DepositReading`] | unchanged | absent | each linear locus's certified step, the certified storage growth `ε_k` and its product, the successor's per-tick amplitude growth, commit, bits against `B_Θ` |
//! | `release` | the released face, or a declared absence when the rule holds | absent | absent (FOUND is campaign 3's) | the anchor's | the pending binding | the width read from the receiving phases' fibres against the grain, the rule's decision, the RIDE/FOUND split |
//! | `close_aeon` | the [`AeonBoundary`] (its collapse names the released loci and their remainders; the staged deposits it refuses) | the transpose of `V` per pending ratio, or its separator ([`Transpose`]) | absent (the released loci are the boundary's collapse) | the aeon readings | the admitted family | the boundary |
//! | `discard` | the handle removed | absent | absent | unchanged | absent | bits freed |
//!
//! [definition; agent-inferred] **The release's width is read from its receiving phases**
//! ([`release_width`]): the receiver reads each class's exponent at its grain `L_R`, and reading
//! every exponent within its cell moves each code length by at most the largest fibre `ε_c`
//! (Lean `HNN/Ratio.face_code_length_within_grain`), so the certified width of the released code
//! lengths over the receiver's fibre is `max_(j, c) ε_c < 1/L_R`, the tolerance its grain declares.
//! It is zero exactly when every logit sits on its cell's representative. The RIDE/FOUND split of
//! the receiving ring's last anchor against the ring's parametron is a reading
//! ([`resonance_reading`], `compression::resonance_split`); campaign 1's unit-weight rings have a
//! singular capacity (their cycle Laplacian), so the split is a declared absence until campaign 2
//! declares `C_g`.

//! [definition] **The word's return** ([`Word::pull_back`]): the ratio's covector `R⁻¹dR` on the
//! logits pulled back through `R` and `P_R^(τ_R)` to the receiving anchors, then through the ticks
//! in reverse over the word's own per-tick waves, to the opening storage. It claims no inverse of a
//! step (design R2 H2): each reverse step is the transpose of the linear map that tick executed at
//! its fixed operands (the junctions' executed weights, the lattice charts of `(I − ½K_r)⁻¹` and
//! `m_a⁻¹`: the executed adjoint, Lean `HNN/LatticeWord.executed_adjoint_unique`, never an exact
//! inverse), composed in reverse order, its own transients carried on the word's lattice with error
//! feedback and their remainders released at the open ([`WordReturn::released`]; the lattice word) (Lean
//! `HolonicAdjointNormalization.dualMap_comp_reverse_order`, `HNN/Word.reaction_stage_adjoint`,
//! `HNN/Propagation.{trajectory_pairing, word_variation_exact, covector_causal_cone}`, proved on the
//! abstract block operator; the concrete-tick bridge is owed in #62).
//! It accepts only a [`RatioCovector`], which only a [`HolonRatio`] constructs (guard 10).
//!
//! [definition; agent-inferred, October 11; the enforcement record §4] **The return is issued by
//! the comparison that owns its Word and read binding** (G14). `Word::pull_back` takes a covector,
//! a receiving map, a lift and receiving phases as independent arguments, so a covector of another
//! comparison of compatible shape, or a changed `R` or lift, would pass its shape checks. It is
//! therefore crate-private: the public comparison return is [`ExecutionPort::compare`], whose
//! resident holds the producing Word (the kept read), its map, lift and phases, and issues the
//! pullback and a deposit bound to its producer ([`Deposit`]). Neither a scalar loss (guard 10) nor
//! a ratio covector reaches the raw return from outside the crate:
//!
//! ```compile_fail,E0624
//! use holonics::hnn::{RatioCovector, ReceivingPhases, Word};
//! use holonics::ratio::linear::ExactRatMatrix;
//! use num_bigint::BigInt;
//! fn foreign(word: Word<'_>, covector: &RatioCovector, map: &ExactRatMatrix, phases: &ReceivingPhases) {
//!     let _ = word.pull_back(covector, map, &BigInt::from(0), phases);
//! }
//! ```
//!
//! The read-only differential tools stay public and mint nothing publishable:
//! [`Word::pull_back_continuing`] (a covector on a continuing word's change) and
//! [`crate::hnn::reference::compose_return`] (a return composed onto loci, no [`Deposit`]).
//! [`crate::hnn::reference::compose`], public for a device backend's compare, mints a deposit no cut
//! has staged; only the resident whose [`Issuer`] stages it publishes it
//! ([`Constitution::published`]), so a composed deposit reaches no other resident.
//!
//! The per-tick samples it returns are indexed by tick, not by occurrence, and live only in the
//! return that consumes the word.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

use crate::aeon::Reading;
use crate::compression::{CompressionError, ResonanceSplit, resonance_split};
use crate::hnn::HnnError;
use crate::hnn::encoding::Encoded;
use crate::hnn::chart::{ChartReading, Remainders, carry};
use crate::hnn::constitution::{
    Constitution, ContactCandidateScope, DepositReading, FactorStep, JointDeltaUncertainty, LandmarkStep, Lattice,
    LinearStep, Locus, Reach, Sample,
};
use crate::hnn::field::{ConstitutionRead, Current, Field, Ring};
use crate::hnn::keys::KeyLocation;
use crate::hnn::moment::{Ingested, SourceCapacity};
use crate::hnn::propagation::{
    PathAttenuation, TickBalance, conductance_covector, scattering_about,
};
use crate::hnn::ratio::{Faces, HolonRatio, RatioCovector};
use crate::hnn::realization::{apply_rows, entries, indexed};
use crate::hnn::receiving::{ReceivingPhases, ReceivingStep};
use crate::hnn::retention::AeonBoundary;
use crate::hnn::word::Word;
use crate::holon::HolonError;
use crate::holon::contact::FeatureCovector;
use crate::navigator::Clock;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::{add, dot, scale, sub};
use crate::ratio::work::ExactWork;
use crate::ratio::{Rat, integer};
use crate::receiver::face::{DiameterNorm, ReceiverWidth, WidthWitness};
use crate::receiver::receipt::{Receipt, RegionChart};
use crate::receiver::reception::{InteractionReturn, SourceOrder};
use crate::receiver::release::{DecisionRule, ReleaseReturn};

use crate::receiver::reception::{Component, Operation, Requirement, ReturnPart, ValidatedReturn};

// -------------------------------------------------------------------------------------------
// handles

/// [definition; agent-inferred, October 11; the
/// [enforcement record](../../../../research/records/2026-10-11_THE_LIBRARY_ENFORCES_COMPOSITION_HANDLES_DEPOSITS_RETURNS_AND_FOUNDINGS_ARE_BOUND_TO_THEIR_PRODUCERS.md)
/// §2] **A resident's occurrence**: the identity a mount, a remount or a fork draws once, never
/// reused in the process. It is not a reading: no law, receipt or state bit reads it, and two
/// occurrences of equal represented values differ (the endgame record §3h: "never the same, ever").
/// Every handle carries its issuing occurrence, so a handle is admitted only by the resident that
/// issued it. There is no public constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Occurrence(u64);

/// The process's occurrences drawn so far; each draw is one atomic increment.
static OCCURRENCES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl Occurrence {
    fn stored_bits(self) -> u64 {
        u64::from(u64::BITS - self.0.leading_zeros()).max(1)
    }

    /// A new occurrence, refused once the process has drawn `2^64 − 1`.
    fn drawn() -> Result<Self, HnnError> {
        use std::sync::atomic::Ordering::Relaxed;
        OCCURRENCES
            .fetch_update(Relaxed, Relaxed, |drawn| drawn.checked_add(1))
            .map(|drawn| Self(drawn + 1))
            .map_err(|_| HnnError::OccurrencesExhausted)
    }
}

mod sealed {
    /// [definition; agent-inferred, October 11; the enforcement record §2] **The issuance token**:
    /// a value only this module builds, which every handle's construction takes. A generic bounded
    /// by [`super::Issued`] inherits `at` from this supertrait, so the token, not the seal, keeps
    /// construction inside the issuer (Codex's 9b76b49e).
    pub struct Token(());

    /// The token, for the issuer beside this module.
    pub(super) fn token() -> Token {
        Token(())
    }

    /// Only this module's handle kinds are issued; nothing outside the crate builds one.
    pub trait Issue: Sized {
        fn at(token: Token, resident: super::Occurrence, number: u64) -> Self;
    }
}

/// [definition] **A handle kind** an [`Issuer`] issues: a moment, a pending ratio or a staged
/// deposit. Sealed: the three kinds below are the only ones, and only an issuer builds a value.
pub trait Issued: sealed::Issue + Copy + Ord + std::fmt::Debug {
    /// The occurrence that issued it.
    fn resident(&self) -> Occurrence;
    /// Its resident-local number: a count of what its occurrence issued, never an identity.
    fn number(&self) -> u64;
    /// The handle as one of any kind.
    fn handle(self) -> Handle;
}

macro_rules! handle_kind {
    ($(#[$doc:meta])* $name:ident, $variant:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name {
            resident: Occurrence,
            number: u64,
        }

        impl $name {
            /// The occurrence that issued it.
            pub fn resident(&self) -> Occurrence {
                self.resident
            }
            /// Its resident-local number: a count of what its occurrence issued, never an
            /// identity.
            pub fn number(&self) -> u64 {
                self.number
            }
        }

        impl sealed::Issue for $name {
            fn at(_: sealed::Token, resident: Occurrence, number: u64) -> Self {
                Self { resident, number }
            }
        }

        impl Issued for $name {
            fn resident(&self) -> Occurrence {
                self.resident
            }
            fn number(&self) -> u64 {
                self.number
            }
            fn handle(self) -> Handle {
                Handle::$variant(self)
            }
        }
    };
}

handle_kind!(
    /// A handle to an open [`crate::hnn::SourceMoment`] in the resident that issued it. Opaque: its
    /// occurrence and number are private and only an [`Issuer`] builds one (guard below).
    MomentId,
    Moment
);
handle_kind!(
    /// A handle to an open [`crate::hnn::PendingRatio`] in the resident that issued it.
    PendingId,
    Pending
);
handle_kind!(
    /// A handle to a staged [`Deposit`] in the resident that issued it.
    StagedId,
    Staged
);

/// Any handle the resident holds.
///
/// A handle is never built from a number (G14; the enforcement record §2), so a number another
/// resident issued cannot alias a slot here:
///
/// ```compile_fail,E0423
/// let forged = holonics::hnn::PendingId(1);
/// ```
///
/// ```compile_fail,E0451
/// fn forged(resident: holonics::hnn::port::Occurrence) -> holonics::hnn::StagedId {
///     holonics::hnn::StagedId { resident, number: 1 }
/// }
/// ```
///
/// A generic bounded by [`Issued`] inherits the construction of its sealed supertrait, which takes
/// an issuance token no caller outside this module can name or build:
///
/// ```compile_fail,E0061
/// fn forge<H: holonics::hnn::port::Issued>(r: holonics::hnn::port::Occurrence, n: u64) -> H {
///     H::at(r, n)
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Handle {
    Moment(MomentId),
    Pending(PendingId),
    Staged(StagedId),
}

impl Handle {
    /// The occurrence that issued it.
    pub fn resident(&self) -> Occurrence {
        match self {
            Self::Moment(id) => id.resident(),
            Self::Pending(id) => id.resident(),
            Self::Staged(id) => id.resident(),
        }
    }

    /// Its resident-local number.
    pub fn number(&self) -> u64 {
        match self {
            Self::Moment(id) => id.number(),
            Self::Pending(id) => id.number(),
            Self::Staged(id) => id.number(),
        }
    }
}

/// [definition; agent-inferred, October 11; the enforcement record §4] **The application's declaration
/// that a backend's arithmetic is trusted** (Codex's e742c9f1): implementing [`ExecutionPort`] gives a
/// backend candidates only; its resident's [`Issuer`] stages a deposit only when the application declared
/// the backend trusted, by name, at mount ([`Issuer::trusted`]). What it trusts is the backend's own
/// arithmetic inside its `compare_issued`, which the library does not check; the card's backend
/// (`holonics-cuda`) is the supported trusted realization, with its exact host and card lockstep (the GPU
/// suite) as its parity evidence. A checked device certificate is future work.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrustedBackend {
    name: &'static str,
}

impl TrustedBackend {
    /// The application's named declaration.
    pub fn declared(name: &'static str) -> Self {
        Self { name }
    }

    /// The backend it names.
    pub fn name(&self) -> &'static str {
        self.name
    }
}

/// [definition; agent-inferred, October 11; the enforcement record §2] **The issuance every
/// backend's resident shares**: its occurrence, the count of handles it issued, and, for a fork,
/// the occurrence it was forked from with that occurrence's count at the fork. A resident holds one
/// privately; it is not `Clone` (a copy of a resident is a fork, [`Issuer::forked`]).
///
/// - A **mount** draws a new occurrence with nothing issued ([`Issuer::mounted`]).
/// - A **remount** draws a new occurrence too ([`Issuer::remounted`]): the saved count continues
///   as a count, which is not identity (the endgame record §3h), so no handle issued before the
///   save is admitted. The remount's own law re-issues each slot it restores
///   ([`Issuer::restored`]), and the caller reads the re-issued handles from the resident
///   (`ExecutionPort::read`).
/// - A **fork** draws a new occurrence and re-issues, on request, exactly the handles its origin
///   issued before the fork ([`Issuer::reissued`]); a handle the origin issues after the fork, or
///   any other resident's, is refused.
#[derive(Debug, PartialEq, Eq)]
pub struct Issuer {
    occurrence: Occurrence,
    count: u64,
    origin: Option<(Occurrence, u64)>,
    /// The pending handles whose comparison's deposit was staged here: each once.
    staged: std::collections::BTreeSet<u64>,
    /// The trusted backend the application declared at mount; `None`: candidates only.
    trusted: Option<TrustedBackend>,
}

impl Issuer {
    /// A mount's issuance: a new occurrence, nothing issued, and no trust declared: its resident's
    /// comparisons are candidates, and it stages nothing ([`Issuer::stage`]).
    pub fn mounted() -> Result<Self, HnnError> {
        Ok(Self {
            occurrence: Occurrence::drawn()?,
            count: 0,
            origin: None,
            staged: std::collections::BTreeSet::new(),
            trusted: None,
        })
    }

    /// A mount's issuance under the application's declaration that its backend is trusted.
    pub fn trusted(declaration: &TrustedBackend) -> Result<Self, HnnError> {
        Ok(Self {
            trusted: Some(declaration.clone()),
            ..Self::mounted()?
        })
    }

    /// The trusted backend declared at mount, if any.
    pub fn trust(&self) -> Option<&TrustedBackend> {
        self.trusted.as_ref()
    }

    /// A remount's issuance: a new occurrence whose count continues `count`, the saved count.
    pub fn remounted(count: u64, trusted: Option<&TrustedBackend>) -> Result<Self, HnnError> {
        Ok(Self {
            occurrence: Occurrence::drawn()?,
            count,
            origin: None,
            staged: std::collections::BTreeSet::new(),
            trusted: trusted.cloned(),
        })
    }

    /// A fork's issuance: a new occurrence continuing this count, which re-issues only what this
    /// occurrence issued up to now.
    pub fn forked(&self) -> Result<Self, HnnError> {
        Ok(Self {
            occurrence: Occurrence::drawn()?,
            count: self.count,
            origin: Some((self.occurrence, self.count)),
            staged: self.staged.clone(),
            trusted: self.trusted.clone(),
        })
    }

    /// The occurrence this issuance belongs to.
    pub fn occurrence(&self) -> Occurrence {
        self.occurrence
    }

    /// How many handles this occurrence and its predecessors' counts issued (a count).
    pub fn count(&self) -> u64 {
        self.count
    }

    /// **The next handle, previewed**: nothing is issued until [`Issuer::publish`] commits it, so a
    /// refused method publishes no handle.
    pub fn next<H: Issued>(&self) -> Result<H, HnnError> {
        let number = self
            .count
            .checked_add(1)
            .ok_or(HnnError::HandleCounterExhausted)?;
        Ok(H::at(sealed::token(), self.occurrence, number))
    }

    /// **Publish a previewed handle**: refused unless it is this issuance's next.
    pub fn publish<H: Issued>(&mut self, handle: &H) -> Result<(), HnnError> {
        if *handle != self.next::<H>()? {
            return Err(HnnError::ForeignHandle {
                handle: handle.handle(),
                resident: self.occurrence,
            });
        }
        self.count = handle.number();
        Ok(())
    }

    /// The next handle, issued at once.
    pub fn issue<H: Issued>(&mut self) -> Result<H, HnnError> {
        let handle = self.next::<H>()?;
        self.publish(&handle)?;
        Ok(handle)
    }

    /// **Stage a deposit under this occurrence** (the enforcement record §3): a deposit no cut has
    /// staged takes this one; a deposit another occurrence staged is refused
    /// ([`HnnError::ForeignDeposit`]). Only a deposit staged here is published by this resident's
    /// constitution ([`Constitution::published`]).
    ///
    /// [agent-inferred, October 11; Codex's 3454ad18, 4d880915, 9a82d5eb] Only a deposit composed under
    /// a comparison a loan prepared for a pending handle this occurrence issued (admitted, never a
    /// preview) is staged here, and each handle's once: a deposit of another resident's request, of an
    /// unissued number, of no request, or a second deposit of one request is refused.
    pub fn stage(&mut self, mut deposit: Deposit) -> Result<Deposit, HnnError> {
        self.admit_stage(&deposit)?;
        self.staged.insert(deposit.requested_for().expect("admitted request").number());
        deposit.producer.cut = Some(self.occurrence);
        Ok(deposit)
    }

    /// Validate on the actual issuer without publishing a staged handle. The paired owner
    /// holds an exclusive Resident borrow from this check through its infallible commit.
    pub(crate) fn admit_stage(&self, deposit: &Deposit) -> Result<(), HnnError> {
        // Only a handle this occurrence issued (admitted: its occurrence, and a number its count
        // reached; never an unpublished preview) stages (Codex's 9a82d5eb).
        let handle = deposit
            .producer
            .request
            .as_ref()
            .filter(|request| self.admit(&request.pending).is_ok())
            .map(|request| request.pending.number());
        if self.trusted.is_none() {
            return Err(HnnError::Unadmitted {
                reason: "a deposit is staged only by an issuer whose backend the application declared trusted at mount (G14)",
            });
        }
        let refused = HnnError::ForeignDeposit {
            commit: deposit.commit,
        };
        match (deposit.producer.cut, handle) {
            (Some(cut), _) if cut != self.occurrence => Err(refused),
            (_, None) => Err(refused),
            (_, Some(number)) if self.staged.contains(&number) => Err(refused),
            (_, Some(_)) => Ok(()),
        }
    }

    /// **Admit a presented handle**: refused with [`HnnError::ForeignHandle`] unless this
    /// occurrence issued it.
    pub fn admit<H: Issued>(&self, handle: &H) -> Result<(), HnnError> {
        if handle.resident() == self.occurrence && handle.number() <= self.count {
            Ok(())
        } else {
            Err(HnnError::ForeignHandle {
                handle: handle.handle(),
                resident: self.occurrence,
            })
        }
    }

    /// **A fork's re-issue** of a handle its origin issued before the fork: the same number under
    /// this occurrence, naming the slot the fork copied. A handle of this occurrence is returned as
    /// it is; any other is refused.
    pub fn reissued<H: Issued>(&self, handle: H) -> Result<H, HnnError> {
        if handle.resident() == self.occurrence {
            self.admit(&handle)?;
            return Ok(handle);
        }
        match self.origin {
            Some((origin, at)) if handle.resident() == origin && handle.number() <= at => {
                Ok(H::at(sealed::token(), self.occurrence, handle.number()))
            }
            _ => Err(HnnError::ForeignHandle {
                handle: handle.handle(),
                resident: self.occurrence,
            }),
        }
    }

    /// **Whether this issuance continues `occurrence` past `count`**: it is that occurrence, or a fork
    /// of it taken once that occurrence had issued `count` handles. Its later handles are then issued
    /// after that count, so a count staged there is compared along one lineage.
    pub fn descends_from(&self, occurrence: Occurrence, count: u64) -> bool {
        (self.occurrence == occurrence && self.count >= count)
            || self
                .origin
                .is_some_and(|(origin, at)| origin == occurrence && at >= count)
    }

    /// **A remount's re-issue** of a slot it restored at its saved local `number`: refused for a
    /// number this count does not reach.
    pub fn restored<H: Issued>(&self, number: u64) -> Result<H, HnnError> {
        if number == 0 || number > self.count {
            return Err(HnnError::ContinuingState {
                what: "a restored handle's number against the continued count",
            });
        }
        Ok(H::at(sealed::token(), self.occurrence, number))
    }
}

// -------------------------------------------------------------------------------------------
// the return

/// **The source order of a lift point** after `cells` cells: each ring's lift read in turns of its
/// period, the owner's split into windings and open phase (`aeon::Reading`, Lean
/// `Aeon/Clock/Winding.reading_split`). It is the reading of the ring's own clock over the aeon
/// from the lift's origin (`reading_navigatorClock`); the word is not built, since the reading is
/// the displacement.
pub fn source_order(field: &Field, lift: &[BigInt], cells: u64) -> SourceOrder {
    SourceOrder {
        rings: field
            .rings()
            .iter()
            .zip(lift)
            .map(|(ring, tau)| {
                Reading::of_turns(&Rat::new(tau.clone(), BigInt::from(ring.period())))
            })
            .collect(),
        cells,
    }
}

/// [definition] **What a method's receipt reads beyond the common fields**, one arm per method.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptDetail {
    /// `ingest`: cells accessed, the moment's dense bits, its source-state capacity (the checked
    /// reading on its admitted clock, with the retained leaky coordinates where carried:
    /// `hnn::moment::SourceCapacity::checked_of`) against the source's `n ⌈log₂|A|⌉`, and whether the
    /// joint clock carried out.
    Ingest {
        cells: u64,
        moment_bits: u64,
        capacity: SourceCapacity,
        source_bits: u64,
        carry_out: bool,
    },
    /// `locate_keys`: per ring the fibre's size, its orbits, whether it fell back, its minimal
    /// failing loop, the candidates checked and the propagation work; and each ring's jump.
    Keys {
        fibres: Vec<usize>,
        orbits: Vec<usize>,
        fell_back: Vec<bool>,
        failing_loops: Vec<Option<Vec<usize>>>,
        candidates: Vec<u64>,
        work: Vec<u64>,
        jumps: Vec<i64>,
    },
    /// `refine`: the diamond's retained loci, the change's power released at the word's end, its
    /// peak bits inside the word, the source-to-receiver path attenuation at the cut (review C2), so
    /// a shielded receiver is reported as a located cause; and (the lattice word) every executed chart's
    /// reading (its certificate against the target, its refinement's steps and seed), the carried
    /// remainders the word released at its end, the last junction's residual, and each declared
    /// resonator's balance over the word and the word's whole balance (campaign 2).
    Refine {
        reached: Vec<Locus>,
        released_power: Rat,
        peak_bits: u64,
        path: PathAttenuation,
        charts: Vec<ChartReading>,
        remainders: Remainders,
        last: Rat,
        /// Each declared ring resonator's balance over the word (campaign 2,
        /// `hnn::word::ResonatorBalance`), in ring order; empty where none is declared.
        resonators: Vec<crate::hnn::word::ResonatorBalance>,
        /// The whole word's balance (campaign 2, `hnn::word::WordBalance::of` its release), which
        /// the exposure carries across the commit that follows and checks at every word.
        word: Box<crate::hnn::word::WordBalance>,
    },
    /// `compare`: the epoch's code length (the KL part, enclosed), phase excess, each phase's
    /// winding, the residual of the wave's logits against the emitted ones, the loci reached, the
    /// remainders the return's carried adjoint released at the open (the lattice word); each
    /// phase's code length under the landmark tree's executed face alone (`tree`: `−log₂ q_T(t_j)`,
    /// the face the population weighs; `hnn::receiving::Scored::tree`) and under the face of its
    /// grain logits alone (`tree_grain`: `hnn::receiving::tree_code_length`, the face the combined
    /// read opens at when the wave reads zero), each at the same standing and address as the
    /// combined face (the landmark tree, the epoch read in cell order); and each phase's code
    /// length under the receiver's scored face, its population over the tree's and the combined
    /// face (ruling A; `hnn::receiving::receiving_population`), whose sum is the epoch's code
    /// length. The Holon ratio (its phases' code lengths, excess and windings) is the combined
    /// face's, whose covector the wave learns from.
    Compare {
        code_length: crate::ratio::algebraic::ExactInterval,
        excess: Rat,
        windings: Vec<BigInt>,
        residual: Vec<Vec<Rat>>,
        reached: Vec<Locus>,
        released: Remainders,
        tree: Vec<crate::ratio::algebraic::ExactInterval>,
        tree_grain: Vec<crate::ratio::algebraic::ExactInterval>,
        model: Vec<crate::ratio::algebraic::ExactInterval>,
    },
    /// `deposit`: the applied reading and the re-read code length of the deposit's own targets at
    /// the successor (the first law's deposition term).
    Deposit {
        reading: DepositReading,
        reread: crate::ratio::algebraic::ExactInterval,
    },
    /// `release`: the width read from the receiving phases' fibres against the grain, the declared
    /// rule's decision, and the RIDE/FOUND split of the receiving ring's last anchor, its real and
    /// imaginary parts (a reading; a declared absence where the ring's capacity is singular).
    Release {
        width: ReceiverWidth,
        tolerance: Rat,
        decision: ReleaseReturn,
        split: [Component<ResonanceSplit>; 2],
    },
    /// `close_aeon`: the boundary is the forward component.
    Boundary,
    /// `discard`: the bits freed.
    Discard { bits: u64 },
}

/// [definition] **A method's receipt**: per-ring regions in their own clocks (each ring's tick count
/// as a count, its clock unit the ring's step), each full tick's power balance, the work counted,
/// the receivers' fibres, and the method's detail.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortReceipt {
    pub rings: Receipt,
    pub balances: Vec<TickBalance>,
    pub work: ExactWork,
    pub unresolved: Vec<Vec<Rat>>,
    pub detail: ReceiptDetail,
}

/// **Per-ring regions in their own clocks**: each ring's tick count, a count (clock exponent 0)
/// whose clock unit is the ring's step.
fn ring_receipt(ticks: &[u64], unit: &Rat) -> Result<Receipt, HnnError> {
    let charts = ticks
        .iter()
        .map(|_| RegionChart::new(Rat::one(), unit.clone(), 0))
        .collect::<Result<Vec<_>, HolonError>>()?;
    Ok(Receipt::new(
        ticks
            .iter()
            .map(|t| Rat::from_integer(BigInt::from(*t)))
            .collect(),
        charts,
    )?)
}

/// [definition] **A method's receipt in the port's one form**, for every backend: the rings' tick
/// counts in their own clocks (unit the ring's step), the counted work and the method's detail;
/// the balances and the receivers' fibres are filled by the methods that read them.
pub fn port_receipt(
    ticks: &[u64],
    unit: &Rat,
    work: ExactWork,
    detail: ReceiptDetail,
) -> Result<PortReceipt, HnnError> {
    Ok(PortReceipt {
        rings: ring_receipt(ticks, unit)?,
        balances: Vec::new(),
        work,
        unresolved: Vec::new(),
        detail,
    })
}

/// **Count the entries a method wrote** in its work (`ExactWork`'s own counting: each entry's
/// numerator and denominator bits), for every backend's receipt.
pub fn wrote_all<'a>(work: &mut ExactWork, values: impl IntoIterator<Item = &'a Rat>) {
    for value in values {
        work.wrote(value);
    }
}

/// **Count `steps` steps in sequence** in a method's work (its dependency span).
pub fn stepped(work: &mut ExactWork, steps: u64) {
    for _ in 0..steps {
        work.stepped();
    }
}

/// **Widen a method's resident reading** to `entries`.
pub fn resident(work: &mut ExactWork, entries: u64) {
    work.resident(entries);
}

/// **Count `count` additions** in a method's work.
pub fn added(work: &mut ExactWork, count: u64) {
    work.added(count);
}

/// [definition] **The boundary's pullback of one pending ratio** (design (c), `close_aeon`): the
/// transpose of `V` on it, the retained loci its diamond reads, onto which its covectors pull back
/// by `Vᵀ` (the inclusion of the retained loci); or, when it reads a released locus, its separator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Transpose {
    Retained(Vec<Locus>),
    Separator(Vec<Locus>),
}

/// **The release's width, read from its receiving phases** (module header): over the epoch's
/// faces, the largest fibre `ε_c`, the certified bound on how far any code length moves over the
/// receiver's fibre (Lean `HNN/Ratio.face_code_length_within_grain`), in the supremum norm and
/// attained at the widest `(phase, class)` coordinate; zero, attained at a point, when every logit
/// sits on its cell's representative.
pub fn release_width(phases: &ReceivingPhases, faces: &Faces) -> Result<ReceiverWidth, HnnError> {
    let mut widest: Option<(usize, Rat)> = None;
    let mut coordinate = 0;
    for face in &faces.faces {
        for fibre in face.fibres() {
            if widest.as_ref().is_none_or(|(_, width)| &fibre > width) {
                widest = Some((coordinate, fibre));
            }
            coordinate += 1;
        }
    }
    let (diameter, attaining) = match widest {
        Some((coordinate, width)) if !width.is_zero() => {
            (width, WidthWitness::Coordinate { coordinate })
        }
        _ => (Rat::zero(), WidthWitness::Point),
    };
    ReceiverWidth::issued(
        format!("receiving ring {}", phases.ring()),
        "the code lengths of the pending ratio's faces over the receiver's fibre at its grain",
        DiameterNorm::Supremum,
        diameter,
        attaining,
        coordinate.max(1),
    )
    .map_err(HnnError::from)
}

/// **The RIDE/FOUND split of a ring's anchor, as a reading** (design (a), "Release through modes";
/// `compression::resonance_split`): the anchor's real and imaginary node parts, each split against
/// the ring's parametron at its exchange eigenvalue `ω² = W_K / W_C` (declared by proportional
/// branch weights). A singular capacity, or weights with no single exchange eigenvalue, is a
/// declared absence; nothing is pseudo-inverted.
pub fn resonance_reading(
    ring: &Ring,
    anchor: &[Rat],
) -> Result<[Component<ResonanceSplit>; 2], HnnError> {
    if anchor.len() != ring.width() {
        return Err(HnnError::Shape {
            what: "a ring's anchor",
            expected: ring.width(),
            found: anchor.len(),
        });
    }
    let parametron = ring.parametron();
    let (capacity, stiffness) = (parametron.capacity(), parametron.inverse_inductance());
    let eigenvalue = match (capacity.first(), stiffness.first()) {
        (Some(c), Some(k)) if !c.is_zero() => {
            let ratio = k / c;
            capacity
                .iter()
                .zip(stiffness)
                .all(|(c, k)| k == &(&ratio * c))
                .then_some(ratio)
        }
        _ => None,
    };
    let Some(eigenvalue) = eigenvalue else {
        return Ok([
            Component::Absent("the ring's weights declare no single exchange eigenvalue"),
            Component::Absent("the ring's weights declare no single exchange eigenvalue"),
        ]);
    };
    let part = |offset: usize| -> Result<Component<ResonanceSplit>, HnnError> {
        let drive: Vec<Rat> = anchor.iter().skip(offset).step_by(2).cloned().collect();
        match resonance_split(parametron, &drive, &eigenvalue) {
            Ok(split) => Ok(Component::Present(split)),
            Err(CompressionError::SingularCapacity) => Ok(Component::Absent(
                "the ring's capacity C_g = Bᵀ W_C B is singular (campaign 1's unit-weight cycle); \
                 the split is refused, not pseudo-inverted, until campaign 2 declares C_g",
            )),
            Err(refusal) => Err(refusal.into()),
        }
    };
    Ok([part(0)?, part(1)?])
}

/// [definition] **The backend's own census**: the pending capacity it admits, the declared
/// constitution budget, and its arithmetic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub pending_capacity: usize,
    pub budget: u64,
    pub arithmetic: &'static str,
}

// -------------------------------------------------------------------------------------------
// the pullback and the deposit

/// [definition] **One ring's pullback**: the gradients of the ratio's log on its element material
/// (the passive factor, the contrast port, the slices), its sheet-class covector
/// `g_σρ = Σ_t Re⟨u_t, A_ρ x̄_t⟩`, its standing through the declared lock chart, and on a source
/// ring its source ports and the covector on its moment `M_g[c]`.
///
/// [definition; agent-inferred, October 12; the ring columns record §5c] **The declared chart.** On
/// a lattice Word these are the gradients of the executed straight-through map: the executed charts,
/// with every split read as the identity. Where the ring population rode the Word, they are read forward
/// and exactly; otherwise they come from the reverse reading, which splits its own adjoints. They are not
/// derivatives of a split or of a recalculated chart, and the certified step built on them certifies
/// the declared local step, not a finite decrease of the quantized score. On an exact Word they are the
/// derivatives of the ratio's log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingPullback {
    pub ring: usize,
    pub passive: ExactRatMatrix,
    pub contrast: ExactRatMatrix,
    pub slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    pub classes: Vec<Rat>,
    pub standing: Vec<Rat>,
    pub source: Option<ExactRatMatrix>,
    pub pair: Vec<(usize, [Vec<Vec<Rat>>; 3])>,
    pub moment: Option<Vec<Vec<Rat>>>,
}

/// [definition] **One contact's pullback**: its feature covector `(λ_Δ, λ_Q, λ_DQ)` (campaign 1's
/// word reads the pair only through `Q`, so `λ_Δ = 0` and `λ_DQ = 0`; `λ_Q` is carried in units of
/// `ln 2`, a declared factor), the conductance covector `λ_G`, the gradients on its channel factors,
/// and the key covector's reading: the pair's return to its two screws' parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactPullback {
    pub contact: usize,
    pub feature: FeatureCovector,
    pub conductance: Rat,
    pub storage: ExactRatMatrix,
    pub stiffness: ExactRatMatrix,
    pub dissipation: ExactRatMatrix,
    pub key: [Rat; 2],
}

/// [definition] **The complete geometry and feature pullback** of a compare (design (c),
/// `Pullback`): per ring, per contact, and the receiving map `R`. Gradients of the ratio's log
/// (`∂ℓ/∂·`); the key covector is a reading only. On a lattice Word they are read in the declared
/// straight-through chart ([`RingPullback`]), not as derivatives of a split. A recorded ring's own
/// material is excluded from its Word's variation: its element, resonator and source port compose no
/// step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pullback {
    pub rings: Vec<RingPullback>,
    pub contacts: Vec<ContactPullback>,
    pub resonators: Vec<ResonatorPullback>,
    pub receiving: (usize, ExactRatMatrix),
}

/// [definition] **The staged material return** (design (c), `Deposit`): keyed by locus, inside the
/// causal diamond of the source rings and the receiver, at the constitution commit it was computed
/// at: what reached each linear locus inside its diamond, the factor families' steps and the
/// receiving parametron's landmark steps (the landmark tree), one per reached comparison in cell
/// order; and its reach (`hnn::constitution::Reach`: the stations, re-entries and phases its
/// covectors summed), which the certified step reads. Only a compare builds one (`hnn::reference`).
///
/// [definition; agent-inferred, October 11; the enforcement record §3] **Bound to its producer.** A
/// deposit carries the material it was computed on, by value, and the cut whose comparison staged it
/// (a resident's occurrence, [`Issuer::stage`]). Every successor law refuses it on other material
/// ([`HnnError::ForeignDeposit`]) or at another commit ([`HnnError::StaleDeposit`]), and the public
/// publication ([`Constitution::published`]) refuses it under another resident's issuer. The
/// producer is provenance, not a represented value: two deposits with equal steps are equal.
#[derive(Clone, Debug)]
pub struct Deposit {
    commit: u64,
    /// The original WordReturn's native opening coaction, retained only for
    /// this issued staged comparison's admitted prospective port actions.
    /// It is a bounded reached moment, not a replayable source/Word history.
    reached_opening: Option<Vec<Vec<Rat>>>,
    linear: Vec<LinearStep>,
    factors: Vec<FactorStep>,
    landmarks: Vec<LandmarkStep>,
    receiving: Vec<ReceivingStep>,
    reached: Vec<Locus>,
    reach: Option<Reach>,
    /// Exact comparison-covector radii paired with this deposit's center and producer.
    joint_uncertainties: std::collections::BTreeMap<
        (Locus, crate::hnn::constitution::Family),
        JointDeltaUncertainty,
    >,
    contact_candidate_scope: Option<ContactCandidateScope>,
    producer: Producer,
}

/// The material a deposit was computed on, by value, the compare request its return was issued for,
/// and the cut that staged it.
#[derive(Clone)]
struct Producer {
    material: std::sync::Arc<Constitution>,
    request: Option<ReturnRequest>,
    cut: Option<Occurrence>,
    /// The witness of the comparison the deposit was composed under (the common issuance), checked by
    /// the publication ([`Constitution::published`]); none for a deposit no comparison composed.
    comparison: Option<crate::hnn::reference::ComparisonWitness>,
}

/// The producer is read by its commit and cut; the material is the constitution's own reading.
impl std::fmt::Debug for Producer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Producer")
            .field("commit", &self.material.commit())
            .field("request", &self.request)
            .field("cut", &self.cut)
            .finish()
    }
}

impl PartialEq for Deposit {
    fn eq(&self, other: &Self) -> bool {
        self.commit == other.commit
            && self.reached_opening == other.reached_opening
            && self.linear == other.linear
            && self.factors == other.factors
            && self.landmarks == other.landmarks
            && self.receiving == other.receiving
            && self.reached == other.reached
            && self.reach == other.reach
            && self.joint_uncertainties == other.joint_uncertainties
            && self.contact_candidate_scope == other.contact_candidate_scope
    }
}

impl Eq for Deposit {}

impl Deposit {
    /// A deposit computed on `producing`, at its commit, staged by no cut yet.
    pub(crate) fn new(
        producing: &Constitution,
        linear: Vec<LinearStep>,
        factors: Vec<FactorStep>,
        reached: Vec<Locus>,
    ) -> Self {
        Self {
            commit: producing.commit(),
            reached_opening: None,
            linear,
            factors,
            landmarks: Vec::new(),
            receiving: Vec::new(),
            reached,
            reach: None,
            joint_uncertainties: std::collections::BTreeMap::new(),
            contact_candidate_scope: None,
            producer: Producer {
                material: std::sync::Arc::new(producing.clone()),
                request: None,
                cut: None,
                comparison: None,
            },
        }
    }

    /// A deposit computed on the shared producing material (the composition's own).
    pub(crate) fn new_on(
        material: std::sync::Arc<Constitution>,
        linear: Vec<LinearStep>,
        factors: Vec<FactorStep>,
        reached: Vec<Locus>,
    ) -> Self {
        Self {
            commit: material.commit(),
            reached_opening: None,
            linear,
            factors,
            landmarks: Vec::new(),
            receiving: Vec::new(),
            reached,
            reach: None,
            joint_uncertainties: std::collections::BTreeMap::new(),
            contact_candidate_scope: None,
            producer: Producer {
                material,
                request: None,
                cut: None,
                comparison: None,
            },
        }
    }

    /// A part of this deposit's steps on the same producer and cut, with no reach declared.
    pub(crate) fn part(
        &self,
        linear: Vec<LinearStep>,
        factors: Vec<FactorStep>,
        reached: Vec<Locus>,
    ) -> Self {
        let joint_uncertainties = self
            .joint_uncertainties
            .iter()
            .filter(|((locus, family), _)| {
                factors
                    .iter()
                    .any(|step| step.gradient.locus() == *locus && step.gradient.family() == *family)
            })
            .map(|(key, uncertainty)| (*key, uncertainty.clone()))
            .collect();
        Self {
            commit: self.commit,
            reached_opening: self.reached_opening.clone(),
            linear,
            factors,
            landmarks: Vec::new(),
            receiving: Vec::new(),
            reached,
            reach: None,
            joint_uncertainties,
            contact_candidate_scope: self.contact_candidate_scope.clone(),
            producer: self.producer.clone(),
        }
    }

    /// Bind exact componentwise covector radii to the factor steps of this same producer-bound
    /// deposit. A radius without its center step, or two radii for one family, is refused.
    pub(crate) fn with_joint_uncertainties(
        mut self,
        uncertainties: Vec<JointDeltaUncertainty>,
    ) -> Result<Self, HnnError> {
        let mut bound = std::collections::BTreeMap::new();
        for uncertainty in uncertainties {
            let key = uncertainty.key();
            if !self
                .factors
                .iter()
                .any(|step| (step.gradient.locus(), step.gradient.family()) == key)
            {
                return Err(HnnError::Unadmitted {
                    reason: "a joint contact uncertainty is bound to a factor step in its deposit",
                });
            }
            if bound.insert(key, uncertainty).is_some() {
                return Err(HnnError::Unadmitted {
                    reason: "a joint contact factor has one comparison uncertainty radius",
                });
            }
        }
        self.joint_uncertainties = bound;
        Ok(self)
    }

    /// Bind a charted/recorded conditional selector authorization issued by the actual ContactCut.
    /// This is a selector scope only; it carries no differential or finite-decrease proof.
    pub(crate) fn with_contact_candidate_scope(
        mut self,
        scope: ContactCandidateScope,
    ) -> Result<Self, HnnError> {
        if self.contact_candidate_scope.is_some()
            || !matches!(scope, ContactCandidateScope::RecordedConditional { .. })
        {
            return Err(HnnError::Unadmitted {
                reason: "a deposit has one source-issued recorded conditional contact selector scope",
            });
        }
        self.contact_candidate_scope = Some(scope);
        Ok(self)
    }

    /// The source-issued candidate selector scope, when the actual ContactCut supplied one.
    pub(crate) fn contact_candidate_scope(&self) -> Option<&ContactCandidateScope> {
        self.contact_candidate_scope.as_ref()
    }

    /// Exact producer material, the raw-factor baseline for every actual-delta certificate,
    /// including a budget retry whose predecessor forgot precision.
    pub(crate) fn producer_material(&self) -> &Constitution {
        self.producer.material.as_ref()
    }

    /// The exact comparison uncertainty radii bound to this deposit's center.
    pub(crate) fn joint_uncertainties(
        &self,
    ) -> &std::collections::BTreeMap<
        (Locus, crate::hnn::constitution::Family),
        JointDeltaUncertainty,
    > {
        &self.joint_uncertainties
    }

    /// The pending handle whose loan's comparison composed it, when one did.
    pub fn requested_for(&self) -> Option<PendingId> {
        self.producer.request.as_ref().map(|request| request.pending)
    }

    /// The full current encoded target of this issued native comparison.
    /// Paired authority requires its own future codec and is not downgraded.
    pub(crate) fn capture_target(&self) -> Option<&Encoded> {
        match &self.producer.request.as_ref()?.target {
            ReturnTarget::Encoded(target) => Some(target),
            ReturnTarget::Paired(_) => None,
        }
    }

    /// Actual native ring-opening covectors of the original issued comparison.
    /// A raw/unbound deposit carries none. Only checked compose installs these.
    pub fn reached_opening(&self) -> Option<&[Vec<Rat>]> {
        self.reached_opening.as_deref()
    }

    pub(crate) fn with_reached_opening(mut self, back: &WordReturn) -> Self {
        self.reached_opening = Some(back.opening().to_vec());
        self
    }

    /// Exact equality with the issued full request, including target encoding and chart.
    pub(crate) fn matches_request(&self, request: &ReturnRequest) -> bool {
        self.producer.request.as_ref() == Some(request)
    }

    /// The deposit composed under `comparison` (its witness), checked where it is published.
    pub(crate) fn compared_under(mut self, comparison: crate::hnn::reference::ComparisonWitness) -> Self {
        self.producer.comparison = Some(comparison);
        self
    }

    /// The witness of the comparison the deposit was composed under, when one composed it.
    pub(crate) fn comparison_witness(&self) -> Option<&crate::hnn::reference::ComparisonWitness> {
        self.producer.comparison.as_ref()
    }

    /// The deposit with the compare request its return was issued for (the composition's act).
    pub(crate) fn requested(mut self, request: Option<ReturnRequest>) -> Self {
        self.producer.request = request;
        self
    }

    /// Whether `constitution` is the material this deposit was computed on (by value).
    pub fn produced_on(&self, constitution: &Constitution) -> bool {
        self.producer.material.as_ref() == constitution
    }

    /// The cut that staged it, when a resident has.
    pub fn cut(&self) -> Option<Occurrence> {
        self.producer.cut
    }

    /// **A counterfactual binding for law tests**: the same steps bound to `material` (a test's
    /// counterfactual predecessor, e.g. `Constitution::without_prior_pairs`), named as such.
    #[cfg(test)]
    pub(crate) fn counterfactual_on(&self, material: &Constitution) -> Self {
        self.rebound(std::sync::Arc::new(material.clone()))
    }

    /// The deposit carried across a collapse that kept every locus it reaches: bound to the
    /// collapsed material (`hnn::retention::collapse_carrying`, Lean `HNN/Retention.deposit_descends`).
    pub(crate) fn rebound(&self, material: std::sync::Arc<Constitution>) -> Self {
        Self {
            producer: Producer {
                material,
                request: self.producer.request.clone(),
                cut: self.producer.cut,
                comparison: self.producer.comparison.clone(),
            },
            ..self.clone()
        }
    }

    /// The deposit with its reach (the certified step's reading of its covectors' sums).
    pub(crate) fn with_reach(self, reach: Reach) -> Self {
        Self {
            reach: Some(reach),
            ..self
        }
    }

    /// Its reach, when declared.
    pub fn reach(&self) -> Option<&Reach> {
        self.reach.as_ref()
    }

    /// The deposit with the receiving face's steps (ruling A; THE_REBUILD U1).
    pub(crate) fn with_receiving(self, receiving: Vec<ReceivingStep>) -> Self {
        Self { receiving, ..self }
    }

    /// The receiving face's steps (`hnn::receiving::ReceivingStep`), in cell order.
    pub fn receiving(&self) -> &[ReceivingStep] {
        &self.receiving
    }

    /// The deposit with the receiving parametron's landmark steps (the landmark tree).
    pub(crate) fn with_landmarks(self, landmarks: Vec<LandmarkStep>) -> Self {
        Self { landmarks, ..self }
    }

    /// The receiving parametron's landmark steps (the landmark tree), in cell order.
    pub fn landmarks(&self) -> &[LandmarkStep] {
        &self.landmarks
    }

    /// The constitution commit the deposit was computed at.
    pub fn commit(&self) -> u64 {
        self.commit
    }

    /// What reached each linear locus inside its diamond.
    pub fn linear(&self) -> &[LinearStep] {
        &self.linear
    }

    /// The factor families' steps.
    pub fn factors(&self) -> &[FactorStep] {
        &self.factors
    }

    /// The loci the deposit reaches: the causal diamond.
    pub fn loci(&self) -> Vec<Locus> {
        self.reached.clone()
    }

    /// Its exact bits, a reading: every entry of every linear sample (its weight, feature,
    /// covector and carried face masses), of every factor step (its descent direction and feature
    /// energy), each by its numerator's and denominator's bits, and of every landmark step (its
    /// address letters' codes and its class, as naturals).
    pub fn bits(&self) -> u64 {
        let bits = |x: &Rat| x.numer().bits() + x.denom().bits();
        let linear: u64 = self
            .linear
            .iter()
            .flat_map(|step| &step.samples)
            .flat_map(|sample| {
                std::iter::once(&sample.weight)
                    .chain(&sample.feature)
                    .chain(&sample.covector)
                    .chain(sample.masses.iter().flatten())
            })
            .map(bits)
            .sum();
        let factors: u64 = self
            .factors
            .iter()
            .map(|step| step.gradient.entries().map(bits).sum::<u64>() + bits(&step.energy))
            .sum();
        let natural = |x: usize| u64::from(usize::BITS - x.leading_zeros()).max(1);
        let landmarks: u64 = self
            .landmarks
            .iter()
            .map(|step| {
                step.address
                    .iter()
                    .map(|letter| natural(letter.code() as usize))
                    .sum::<u64>()
                    + natural(step.class)
            })
            .sum();
        let receiving: u64 = self
            .receiving
            .iter()
            .map(|step| bits(&step.tree) + bits(&step.combined.lower) + bits(&step.combined.upper))
            .sum();
        let uncertainty: u64 = self
            .joint_uncertainties
            .values()
            .fold(0u64, |bits, bound| {
                bits.saturating_add(bound.stored_bits_checked().unwrap_or(u64::MAX))
            });
        let scope_bits = self.contact_candidate_scope.as_ref().map_or(0, |scope| {
            match scope {
                ContactCandidateScope::RecordedConditional {
                    source_identity, cut, producer_commit, opened_at, next_tick,
                    word_lattice_exponent, recording_ring, recording_kind,
                    ..
                } => {
                    let natural = |x: usize| u64::from(usize::BITS - x.leading_zeros()).max(1);
                    let natural_u64 = |x: u64| u64::from(u64::BITS - x.leading_zeros()).max(1);
                    natural(*source_identity)
                        .saturating_add(cut.map_or(0, |cut| cut.stored_bits()))
                        .saturating_add(natural_u64(*producer_commit))
                        .saturating_add(natural(*opened_at))
                        .saturating_add(natural(*next_tick))
                        .saturating_add(word_lattice_exponent.map_or(0, |e| natural_u64(u64::from(e))))
                        .saturating_add(recording_ring.map_or(0, |r| natural(r)))
                        .saturating_add(u64::from(recording_kind.is_some()))
                        .saturating_add(2) // declared tangent grade and continuing-output flag
                }
            }
        });
        linear
            .saturating_add(self.reached_opening.iter().flatten().flatten().map(bits).sum())
            .saturating_add(factors)
            .saturating_add(landmarks)
            .saturating_add(receiving)
            .saturating_add(uncertainty)
            .saturating_add(scope_bits)
    }
}

// -------------------------------------------------------------------------------------------
// the validated returns

/// [definition; agent-inferred, October 11; the enforcement record §7] **An ingest's return** (G14):
/// the moment extended, the source order and the receipt, none omissible. An ingest produces no
/// covector, deposits nothing and reads no receiving phase, so those parts are not fields; the
/// six-component reading is [`IngestReturn::interaction`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IngestReturn {
    pub forward: Ingested,
    pub order: SourceOrder,
    pub receipt: PortReceipt,
}

impl IngestReturn {
    /// The return read in the six components #73 names, the absent ones declared.
    pub fn interaction(
        self,
    ) -> InteractionReturn<Ingested, (), (), Vec<ReceivingPhases>, PortReceipt> {
        InteractionReturn {
            forward: Component::Present(self.forward),
            pullback: Component::Absent("ingestion produces no covector"),
            deposit: Component::Absent("ingestion deposits nothing"),
            order: Component::Present(self.order),
            phases: Component::Absent("nothing is read at ingest"),
            receipt: self.receipt,
        }
    }
}

/// [definition; agent-inferred, October 11; the enforcement record §7] **A compare's return** (G14):
/// the Holon ratio, the complete pullback, the deposit bound to its producer ([`Deposit`]), the
/// source order, the receiving phases read and the receipt, none omissible:
///
/// ```compile_fail,E0063
/// use holonics::hnn::port::{CompareReturn, PortReceipt, Pullback};
/// use holonics::receiver::reception::SourceOrder;
/// fn absent(forward: holonics::hnn::HolonRatio, pullback: Pullback, order: SourceOrder, receipt: PortReceipt) -> CompareReturn {
///     CompareReturn { forward, pullback, order, phases: Vec::new(), receipt }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompareReturn {
    pub forward: HolonRatio,
    pub pullback: Pullback,
    pub deposit: Deposit,
    pub order: SourceOrder,
    pub phases: Vec<ReceivingPhases>,
    pub receipt: PortReceipt,
}

impl CompareReturn {
    /// The return read in the six components #73 names.
    pub fn interaction(
        self,
    ) -> InteractionReturn<HolonRatio, Pullback, Deposit, Vec<ReceivingPhases>, PortReceipt> {
        InteractionReturn {
            forward: Component::Present(self.forward),
            pullback: Component::Present(self.pullback),
            deposit: Component::Present(self.deposit),
            order: Component::Present(self.order),
            phases: Component::Present(self.phases),
            receipt: self.receipt,
        }
    }
}

/// [definition; agent-inferred, October 11; the enforcement record §7] **A deposit's return** (G14):
/// the applied reading and the receipt, neither omissible. The successor is published in the
/// resident; a deposit consumes covectors, leaves the source order and reads no receiving phase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepositReturn {
    pub deposit: DepositReading,
    pub receipt: PortReceipt,
}

impl DepositReturn {
    /// The return read in the six components #73 names, the absent ones declared.
    pub fn interaction(
        self,
    ) -> InteractionReturn<(), (), DepositReading, Vec<ReceivingPhases>, PortReceipt> {
        InteractionReturn {
            forward: Component::Present(()),
            pullback: Component::Absent("a deposit consumes covectors"),
            deposit: Component::Present(self.deposit),
            order: Component::Absent("a deposit leaves the source order unchanged"),
            phases: Component::Absent("nothing is read by a deposit"),
            receipt: self.receipt,
        }
    }
}

/// [definition; agent-inferred, October 11; the enforcement record §7] **What a release emits**
/// (G14): the released faces, or a typed non-emission carrying the decision the declared rule
/// actually returned and the width and fibres it was read on. A held release is never a generic
/// successful empty forward.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Emission {
    Released(Faces),
    Held {
        decision: ReleaseReturn,
        width: ReceiverWidth,
        unresolved: Vec<Vec<Rat>>,
    },
}

impl Emission {
    /// The released faces, `None` when held.
    pub fn released(&self) -> Option<&Faces> {
        match self {
            Self::Released(faces) => Some(faces),
            Self::Held { .. } => None,
        }
    }

    /// The released faces, consumed; `None` when held.
    pub fn into_released(self) -> Option<Faces> {
        match self {
            Self::Released(faces) => Some(faces),
            Self::Held { .. } => None,
        }
    }
}

/// [definition; agent-inferred, October 11; the enforcement record §7] **A release's return** (G14):
/// the emission (released faces or the typed hold), the source order, the receiving phases and the
/// receipt, none omissible.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseReturnOf {
    pub forward: Emission,
    pub order: SourceOrder,
    pub phases: Vec<ReceivingPhases>,
    pub receipt: PortReceipt,
}

impl ReleaseReturnOf {
    /// The return read in the six components #73 names; a hold is the forward's declared absence.
    pub fn interaction(
        self,
    ) -> InteractionReturn<Faces, (), (), Vec<ReceivingPhases>, PortReceipt> {
        InteractionReturn {
            forward: match self.forward {
                Emission::Released(faces) => Component::Present(faces),
                Emission::Held { .. } => {
                    Component::Absent("the declared rule did not release at this receiver")
                }
            },
            pullback: Component::Absent("release is forward only"),
            deposit: Component::Absent("FOUND is campaign 3's; the RIDE/FOUND split is a reading"),
            order: Component::Present(self.order),
            phases: Component::Present(self.phases),
            receipt: self.receipt,
        }
    }
}

/// [definition; agent-inferred, October 11; the enforcement record §7] **What the port's other
/// operations owe in their `InteractionReturn`** (`receiver::reception::Requirement`): every backend
/// validates its return against it before returning. A refine owes its faces, source order and
/// receiving phases.
pub const REFINE_RETURN: Requirement = Requirement::forward_only()
    .and(ReturnPart::Order)
    .and(ReturnPart::Phases);

/// `locate_keys` owes the key location, the published ring clocks and the source order.
pub const LOCATE_KEYS_RETURN: Requirement = Requirement::forward_only()
    .and(ReturnPart::Deposit)
    .and(ReturnPart::Order);

/// `close_aeon` owes the boundary, the transposes, the aeon readings and the admitted family.
pub const CLOSE_AEON_RETURN: Requirement = Requirement::forward_only()
    .and(ReturnPart::Pullback)
    .and(ReturnPart::Order)
    .and(ReturnPart::Phases);

/// `discard` owes its forward.
pub const DISCARD_RETURN: Requirement = Requirement::forward_only();

macro_rules! port_operation {
    ($(#[$doc:meta])* $name:ident, $requirement:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name {}

        impl Operation for $name {
            const REQUIREMENT: Requirement = $requirement;
        }
    };
}

port_operation!(
    /// The port's `refine`, owing [`REFINE_RETURN`].
    RefineOperation,
    REFINE_RETURN
);
port_operation!(
    /// The port's `locate_keys`, owing [`LOCATE_KEYS_RETURN`].
    LocateKeysOperation,
    LOCATE_KEYS_RETURN
);
port_operation!(
    /// The port's `close_aeon`, owing [`CLOSE_AEON_RETURN`].
    CloseAeonOperation,
    CLOSE_AEON_RETURN
);
port_operation!(
    /// The port's `discard`, owing [`DISCARD_RETURN`].
    DiscardOperation,
    DISCARD_RETURN
);

/// [definition; agent-inferred, October 11; the enforcement record §7] **A refine's return, issued**
/// against [`RefineOperation`] (Codex's 02fa2fa2): a generic consumer of the port reads its faces,
/// source order and receiving phases present by construction.
pub type RefineReturn = ValidatedReturn<
    RefineOperation,
    InteractionReturn<Faces, (), (), Vec<ReceivingPhases>, PortReceipt>,
>;

/// A key location's return, issued against [`LocateKeysOperation`].
pub type LocateKeysReturn = ValidatedReturn<
    LocateKeysOperation,
    InteractionReturn<KeyLocation, (), Vec<Option<Clock>>, Vec<ReceivingPhases>, PortReceipt>,
>;

/// A boundary's return, issued against [`CloseAeonOperation`].
pub type CloseAeonReturn = ValidatedReturn<
    CloseAeonOperation,
    InteractionReturn<
        AeonBoundary,
        Vec<(PendingId, Transpose)>,
        (),
        Vec<ReceivingPhases>,
        PortReceipt,
    >,
>;

/// A discard's return, issued against [`DiscardOperation`].
pub type DiscardReturn =
    ValidatedReturn<DiscardOperation, InteractionReturn<(), (), (), Vec<ReceivingPhases>, PortReceipt>>;

// -------------------------------------------------------------------------------------------
// the port

/// [definition] **The execution port** (design (c)). See the module header for each method's six
/// components and consumption. A return holds faces, ratios, readings and handles, never the
/// resident's state, and has no lifetime parameter (guard 2):
///
/// ```compile_fail,E0107
/// fn borrowed(returned: holonics::receiver::reception::InteractionReturn<'static>) {}
/// ```
///
/// A source enters only encoded (THE_MACHINE guard 9): `ingest`, `locate_keys` and `compare` take
/// an `hnn::encoding::Encoded`, never exterior codes or one-hot cells (structural, `E0308`):
///
/// ```compile_fail,E0308
/// use holonics::hnn::port::ExecutionPort;
/// fn bytes<P: ExecutionPort>(port: &P, resident: &mut P::Resident, codes: &[usize]) {
///     let _ = port.ingest(resident, None, codes);
/// }
/// ```
///
/// ```compile_fail,E0308
/// use holonics::hnn::port::ExecutionPort;
/// use holonics::ratio::Rat;
/// fn one_hot<P: ExecutionPort>(port: &P, resident: &mut P::Resident, cells: &[Vec<(usize, Rat)>]) {
///     let _ = port.ingest(resident, None, cells);
/// }
/// ```
///
/// ```compile_fail,E0308
/// use holonics::hnn::port::{ExecutionPort, PendingId};
/// fn target<P: ExecutionPort>(port: &P, resident: &mut P::Resident, pending: PendingId, codes: &[usize]) {
///     let _ = port.compare(resident, pending, codes);
/// }
/// ```
pub trait ExecutionPort {
    /// The field, its lift point, the constitution, the open moments, the open pending ratios and
    /// the staged deposits: on the card for a device.
    type Resident;

    /// The backend's own capacity census.
    fn census(&self) -> Census;

    /// Mounts the field at the lift point with the declared initial constitution (a transfer).
    fn mount(&self, field: &Field, current: &Current) -> Result<Self::Resident, HnnError>;

    /// The field, the lift point, and every open handle with its exact bits (a transfer).
    fn read(
        &self,
        resident: &Self::Resident,
    ) -> Result<(Field, Current, Vec<(Handle, u64)>), HnnError>;

    /// Opens (`None`) or extends a moment with an encoded passage (an empty `Encoded::part` opens
    /// one with nothing taken); stops at a carry-out of the joint clock.
    fn ingest(
        &self,
        resident: &mut Self::Resident,
        moment: Option<&MomentId>,
        cells: &Encoded,
    ) -> Result<(MomentId, IngestReturn), HnnError>;

    /// Locates the ring keys, per ring in carry order, from the crib that closed the aeon (at most
    /// its last cells, already ingested and read), at one offset, and re-keys `λ` with each
    /// published key carried to the boundary. Admitted only between `close_aeon` and the next
    /// ingest (review D1).
    fn locate_keys(
        &self,
        resident: &mut Self::Resident,
        crib: &Encoded,
        offset: usize,
    ) -> Result<LocateKeysReturn, HnnError>;

    /// Borrows the moment and publishes only faces; refused beyond the pending capacity.
    fn refine(
        &self,
        resident: &mut Self::Resident,
        moment: &MomentId,
        phases: &ReceivingPhases,
    ) -> Result<(PendingId, RefineReturn), HnnError>;

    /// Consumes the pending ratio once the compare succeeds; a refusal leaves it open. Provided: it
    /// lends its backend the [`ReturnCapability`] for this one comparison
    /// ([`ExecutionPort::compare_issued`]).
    fn compare(
        &self,
        resident: &mut Self::Resident,
        pending: PendingId,
        target: &Encoded,
    ) -> Result<(StagedId, CompareReturn), HnnError> {
        let capability = ReturnCapability {
            request: ReturnRequest {
                pending,
                target: ReturnTarget::Encoded(target.clone()),
            },
        };
        self.compare_issued(resident, pending, target, capability)
    }

    /// [definition; agent-inferred, October 11; the enforcement record §4] **The backend's compare**,
    /// under the capability [`ExecutionPort::compare`] lends it: a device backend issues its word's
    /// return with it ([`WordReturn::issued`]). Nothing outside this module builds the capability, so
    /// a caller reaches this only through `compare`.
    fn compare_issued(
        &self,
        resident: &mut Self::Resident,
        pending: PendingId,
        target: &Encoded,
        capability: ReturnCapability,
    ) -> Result<(StagedId, CompareReturn), HnnError>;

    /// Consumes the staged deposit once its successor and the first law's re-read are computed,
    /// then publishes both; any other refusal leaves the deposit staged and the resident unchanged.
    /// A successor past the declared budget is answered by forgetting in the constitution
    /// (`Constitution::deposited_within`; each forgetting named in the reading, nothing released
    /// unreported). Refused with `HnnError::ConstitutionBudget` only past every forgetting, which
    /// consumes the deposit; the next deposit is taken on its own, and
    /// nothing stops deposition.
    fn deposit(
        &self,
        resident: &mut Self::Resident,
        staged: StagedId,
    ) -> Result<DepositReturn, HnnError>;

    /// Borrows the pending ratio; the width is read from its receiving phases' fibres and the
    /// tolerance is their grain, never an argument; the decision is a declared rule, as data.
    fn release(
        &self,
        resident: &mut Self::Resident,
        pending: &PendingId,
        decision: &DecisionRule,
    ) -> Result<ReleaseReturnOf, HnnError>;

    /// Refused unless the joint clock has carried out since the last boundary, and unless
    /// `admitted` is contained in the previous boundary's family.
    fn close_aeon(
        &self,
        resident: &mut Self::Resident,
        admitted: &[ReceivingPhases],
    ) -> Result<CloseAeonReturn, HnnError>;

    /// Drops an open moment, pending ratio or staged deposit.
    fn discard(
        &self,
        resident: &mut Self::Resident,
        handle: Handle,
    ) -> Result<DiscardReturn, HnnError>;
}

// -------------------------------------------------------------------------------------------
// the word's return

/// [definition] **One element tick of the return**: the tick, the element's executed midpoint
/// `x̄_t`, its adjoint `u_t = X̂ᵀ s̄_(t+1)` through the executed solve (the exact
/// `(I − ½K)^(−ᵀ) s̄_(t+1)` under the exact law) and the contrast `c_t` it was driven by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElementTick {
    pub tick: usize,
    pub midpoint: Vec<Rat>,
    pub adjoint: Vec<Rat>,
    pub contrast: Vec<Rat>,
}

/// [definition] **One transit tick of the return**: the tick, the solved adjoint
/// `r̄_t = m̂ᵀ ζ̄_t = M_a^(−ᵀ) ω̄_t` through the executed solve, the contact state `(u_t, w_t)` before
/// it and its executed midpoint rate `ω_t`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitTick {
    pub tick: usize,
    pub solved: Vec<Rat>,
    pub displacement: Vec<Rat>,
    pub rate: Vec<Rat>,
    pub midpoint: Vec<Rat>,
}

/// [definition] **What the word's return yields**: the covector on the opening storage of every
/// ring, the element and transit ticks with their adjoints, the conductance covector `∂ℓ/∂G_a` (at
/// each junction read at the executed node potential,
/// [`crate::hnn::propagation::conductance_covector`]), per receiving phase the receiving map's
/// feature `P_R^(τ_R) v_R(e_j)` with the logit gradient, and the adjoint's carried remainders,
/// released at the open ([`Remainders`]; none under the exact law).
///
/// [definition; agent-inferred, October 11; the enforcement record §4] **Issued by its producing
/// owner** (G14; Codex's d8b963a4). Its fields are crate-private and read through accessors. The host's
/// reverse sweep issues it; a comparison owner binds it to the material it ran on (by value), the
/// pending read it compared and the opening the word opened on ([`ReturnBinding`]); a device backend
/// issues it with [`WordReturn::issued`] under the [`ReturnCapability`] only the port's `compare`
/// lends. [`crate::hnn::reference::compose`] composes only a return bound to its own material,
/// pending read and opening, so no caller-authored return (genuine gradients included) mints a
/// deposit. A return no comparison bound (the read-only differential tools') composes nothing.
///
/// ```compile_fail,E0451
/// use holonics::hnn::port::WordReturn;
/// use holonics::hnn::chart::Remainders;
/// fn authored(released: Remainders) -> WordReturn {
///     WordReturn { opening: Vec::new(), elements: Vec::new(), transits: Vec::new(),
///         resonators: Vec::new(), conductance: Vec::new(), reads: Vec::new(), released, binding: None,
///         rings: None }
/// }
/// ```
#[derive(Clone)]
pub struct WordReturn {
    pub(crate) opening: Vec<Vec<Rat>>,
    pub(crate) elements: Vec<Vec<ElementTick>>,
    pub(crate) transits: Vec<Vec<TransitTick>>,
    /// Loaded resonator ticks, indexed by ring and ordered chronologically.
    pub(crate) resonators: Vec<Vec<ResonatorTick>>,
    pub(crate) conductance: Vec<Rat>,
    pub(crate) reads: Vec<(Vec<Rat>, Vec<Rat>)>,
    pub(crate) released: Remainders,
    pub(crate) binding: Option<ReturnBinding>,
    /// [definition; agent-inferred, October 12; the ring columns record §5] The rings' forward returns,
    /// where a ring population rode the producing Word ([`crate::hnn::word::Word::with_ring_run`]):
    /// `reference::compose_ring` reads its passive, slice and sheet entries, energy and per-return
    /// covector scale from them instead of the element ticks. A device's issued return carries none.
    pub(crate) rings: Option<crate::hnn::word::variation::ring::RingReturns>,
}

/// The parts of a word's return, for a device backend to assemble from its executed reverse sweep
/// and hand to [`WordReturn::issued`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordReturnParts {
    pub opening: Vec<Vec<Rat>>,
    pub elements: Vec<Vec<ElementTick>>,
    pub transits: Vec<Vec<TransitTick>>,
    pub resonators: Vec<Vec<ResonatorTick>>,
    pub conductance: Vec<Rat>,
    pub reads: Vec<(Vec<Rat>, Vec<Rat>)>,
    pub released: Remainders,
}

/// [definition; agent-inferred, October 11; the enforcement record §4] **What a return was produced
/// for**: the comparison it returns (its occurrence, which holds the material, pending read, opening,
/// faces and the loan's request).
#[derive(Clone)]
pub(crate) struct ReturnBinding {
    pub(crate) comparison: crate::hnn::reference::ComparisonWitness,
}

/// The compare request a return was issued for: the exact pending ratio's handle (whose occurrence
/// is the comparing resident's) and the full encoded target with its chart.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ReturnRequest {
    pub(crate) pending: PendingId,
    pub(crate) target: ReturnTarget,
}

/// The target kind is explicit. Soft authority requires the proof the actual paired contact
/// issued after binding both producer/source/clock reads; absence of Encoded grants nothing.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ReturnTarget {
    Encoded(Encoded),
    Paired(crate::hnn::reference::PairedReturnBinding),
}

/// [definition; agent-inferred, October 11; the enforcement record §4] **The capability to prepare one
/// comparison, bound to the compare request it was minted for** (Codex's 3454ad18, 4d880915): the
/// port's provided [`ExecutionPort::compare`] mints exactly one per call, bound to the exact pending
/// handle (so to the comparing resident's occurrence) and to the full encoded target, and hands it by
/// value to its backend's [`ExecutionPort::compare_issued`]. It is neither `Copy` nor `Clone`, so one
/// loan prepares one comparison ([`ReturnCapability::prepare`] consumes it), and nothing outside this
/// module builds it. The comparison carries the request into its returns and deposit, and
/// [`Issuer::stage`] stages it once, only under the occurrence and handle it was minted for:
///
/// ```compile_fail,E0451
/// fn lent(pending: holonics::hnn::PendingId) -> holonics::hnn::port::ReturnCapability {
///     holonics::hnn::port::ReturnCapability { request: todo!() }
/// }
/// ```
///
/// ```compile_fail,E0382
/// use holonics::hnn::port::ReturnCapability;
/// use holonics::hnn::pending::Against;
/// use holonics::hnn::{Constitution, Encoded, Field, PendingRatio, WordOpening};
/// fn twice(loan: ReturnCapability, f: &Field, c: &Constitution, r: &PendingRatio, o: &WordOpening, a: Against, t: &Encoded) {
///     let _ = loan.prepare(f, c, r, o, a.clone(), t);
///     let _ = loan.prepare(f, c, r, o, a, t);
/// }
/// ```
pub struct ReturnCapability {
    request: ReturnRequest,
}

impl ReturnCapability {
    /// A native paired comparison admits its own pending producer and two actual faces.
    /// The consumed loan has no encoded target; ordinary prepare cannot consume it.
    pub(crate) fn paired(
        pending: PendingId, binding: crate::hnn::reference::PairedReturnBinding,
    ) -> Result<Self, HnnError> {
        binding.admits(pending)?;
        Ok(Self { request: ReturnRequest { pending, target: ReturnTarget::Paired(binding) } })
    }

    pub(crate) fn paired_request(self, pending: PendingId) -> Result<ReturnRequest, HnnError> {
        self.admits(&pending)?;
        match &self.request.target {
            ReturnTarget::Paired(binding) => binding.admits(pending)?,
            ReturnTarget::Encoded(_) => return Err(HnnError::Unadmitted {
                reason: "a paired loan consumes actual contact-bound faces, not encoded targets",
            }),
        }
        Ok(self.request)
    }

    /// **Admit the pending handle the owner is about to compare** (Codex's 544127d0): refused unless
    /// it is the exact handle this loan was minted for. Every backend's `compare_issued` reads it
    /// before it admits, reads or changes any slot, so a loan for one pending ratio never consumes
    /// another's.
    pub fn admits(&self, pending: &PendingId) -> Result<(), HnnError> {
        if *pending == self.request.pending {
            Ok(())
        } else {
            Err(HnnError::ForeignHandle {
                handle: Handle::Pending(*pending),
                resident: self.request.pending.resident(),
            })
        }
    }

    /// **The comparison this loan was minted for** (consumed: one loan, one comparison): the
    /// [`crate::hnn::reference::compare_phase`] of the backend's own pending read of the loan's exact
    /// handle against the loan's exact encoded target, refused for any other target or chart. The
    /// comparison carries the loan's request, so the returns it issues and the deposit composed from
    /// them are staged only for that handle ([`Issuer::stage`]).
    pub fn prepare(
        self,
        field: &Field,
        constitution: &Constitution,
        ratio: &crate::hnn::PendingRatio,
        opening: &crate::hnn::WordOpening,
        against: crate::hnn::pending::Against,
        target: &Encoded,
    ) -> Result<crate::hnn::reference::ComparePhase, HnnError> {
        if !matches!(&self.request.target, ReturnTarget::Encoded(own) if own == target) {
            return Err(HnnError::Unadmitted {
                reason: "a loan prepares the comparison of its own target and chart (G14)",
            });
        }
        crate::hnn::reference::compare_phase_for(
            field,
            constitution,
            ratio,
            opening,
            against,
            target,
            Some(self.request),
        )
    }

    /// A loan for tests that show what a loan admits.
    #[cfg(test)]
    pub(crate) fn lent(pending: PendingId, target: Encoded) -> Self {
        Self {
            request: ReturnRequest { pending, target: ReturnTarget::Encoded(target) },
        }
    }
}

impl std::fmt::Debug for WordReturn {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WordReturn")
            .field("opening", &self.opening)
            .field("elements", &self.elements)
            .field("transits", &self.transits)
            .field("resonators", &self.resonators)
            .field("conductance", &self.conductance)
            .field("reads", &self.reads)
            .field("released", &self.released)
            .field("bound", &self.binding.as_ref().map(|b| *b.comparison.declaration()))
            .finish()
    }
}

/// Equality of represented values: the binding is provenance (the endgame record §3h).
impl PartialEq for WordReturn {
    fn eq(&self, other: &Self) -> bool {
        self.opening == other.opening
            && self.elements == other.elements
            && self.transits == other.transits
            && self.resonators == other.resonators
            && self.conductance == other.conductance
            && self.reads == other.reads
            && self.released == other.released
    }
}

impl Eq for WordReturn {}

impl WordReturn {
    /// **A device backend's return**, issued under the capability its port's `compare` lent (consumed:
    /// one loan, one return), bound to the request the loan was minted for and to the comparison it
    /// returns (its occurrence: the material, pending read, opening and faces it compared). Refused
    /// when its reads are not one per compared target class, or the loan's targets are not the
    /// comparison's.
    pub fn issued(
        parts: WordReturnParts,
        comparison: &crate::hnn::reference::Comparison,
    ) -> Result<Self, HnnError> {
        if comparison.core().request.is_none() {
            return Err(HnnError::Unadmitted {
                reason: "a device return is issued only for a comparison a loan prepared (G14)",
            });
        }
        if parts.reads.len() != comparison.targets().len() {
            return Err(HnnError::Shape {
                what: "a device return's reads, one per compared target class",
                expected: comparison.targets().len(),
                found: parts.reads.len(),
            });
        }
        let WordReturnParts {
            opening: storage,
            elements,
            transits,
            resonators,
            conductance,
            reads,
            released,
        } = parts;
        Ok(Self {
            opening: storage,
            elements,
            transits,
            resonators,
            conductance,
            reads,
            released,
            binding: None,
            rings: None,
        }
        .bound_to(comparison))
    }

    /// The return bound to the comparison it returns (the comparison owner's act).
    pub(crate) fn bound_to(mut self, comparison: &crate::hnn::reference::Comparison) -> Self {
        self.binding = Some(ReturnBinding {
            comparison: comparison.witness(),
        });
        self
    }

    /// The covector on every ring's opening storage.
    pub fn opening(&self) -> &[Vec<Rat>] {
        &self.opening
    }

    /// The element ticks per ring.
    pub fn elements(&self) -> &[Vec<ElementTick>] {
        &self.elements
    }

    /// The transit ticks per contact.
    pub fn transits(&self) -> &[Vec<TransitTick>] {
        &self.transits
    }

    /// The loaded resonator ticks per ring.
    pub fn resonators(&self) -> &[Vec<ResonatorTick>] {
        &self.resonators
    }

    /// The conductance covector per contact.
    pub fn conductance(&self) -> &[Rat] {
        &self.conductance
    }

    /// Per receiving phase, the receiving map's feature with the logit gradient.
    pub fn reads(&self) -> &[(Vec<Rat>, Vec<Rat>)] {
        &self.reads
    }

    /// The adjoint's carried remainders, released at the open.
    pub fn released(&self) -> &Remainders {
        &self.released
    }

    /// Whether a comparison owner bound it to its producer.
    pub fn is_bound(&self) -> bool {
        self.binding.is_some()
    }

    /// Its parts, for tests that issue them again under a loan.
    #[cfg(test)]
    pub(crate) fn parts(self) -> WordReturnParts {
        WordReturnParts {
            opening: self.opening,
            elements: self.elements,
            transits: self.transits,
            resonators: self.resonators,
            conductance: self.conductance,
            reads: self.reads,
            released: self.released,
        }
    }


}

/// One loaded resonator tick's material-free adjoint operands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResonatorTick {
    pub ring: usize,
    pub tick: usize,
    pub phase: usize,
    pub drive: Vec<Rat>,
    pub displacement: Vec<Rat>,
    pub velocity: Vec<Rat>,
    pub rate: Vec<Rat>,
    /// The transpose solve's RHS covector `r̄ = X̂ᵀ z̄`, carried on the word lattice.
    pub solved: Vec<Rat>,
    pub output: Vec<Rat>,
}

/// One resonator's declared gain covectors, accumulated in its declared basis family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResonatorPullback {
    pub ring: usize,
    /// Loss gradients with respect to `(g_C,g_K,g_D,g_pump[,g_beta])`.
    pub gains: Vec<Rat>,
    /// Exact feature energies used by the factor law.
    pub energy: Vec<Rat>,
}

/// [definition; agent-inferred] **A covector on a word's change** (U6's native generation, whose
/// linear readout consumed it until its retirement, batch H; `hnn::word`'s "Continuing motion
/// within a refinement"): one covector per part of the change a continuing word opens on, in the
/// change's own shape (the storage waves per ring, the arriving waves per contact
/// `[at from, at to]`, the contact states `[u, w]`, and each declared resonator's state `[u, w]`). A
/// continuing word's return reads the covector on its end change (the next word's opening covector)
/// and returns the covector on its opening change.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChangeCovector {
    pub storage: Vec<Vec<Rat>>,
    pub arrivals: Vec<[Vec<Rat>; 2]>,
    pub states: Vec<[Vec<Rat>; 2]>,
    pub resonators: Vec<Option<[Vec<Rat>; 2]>>,
}

impl ChangeCovector {
    /// **The pairing** `⟨μ, x⟩` of the covector with a change of the same shape, every part summed.
    pub fn pairing(&self, change: &crate::hnn::word::EndChange) -> Rat {
        let mut total = Rat::zero();
        for (covector, wave) in self.storage.iter().zip(&change.storage) {
            total += dot(covector, wave);
        }
        for (covector, pair) in self.arrivals.iter().zip(&change.arrivals) {
            total += dot(&covector[0], &pair[0]) + dot(&covector[1], &pair[1]);
        }
        for (covector, state) in self.states.iter().zip(&change.states) {
            total += dot(&covector[0], &state[0]) + dot(&covector[1], &state[1]);
        }
        for (covector, state) in self.resonators.iter().zip(&change.resonators) {
            if let (Some(covector), Some(state)) = (covector, state) {
                total += dot(&covector[0], &state[0]) + dot(&covector[1], &state[1]);
            }
        }
        total
    }
}

impl<'c> Word<'c> {
    /// The exact differential of one receiving anchor through this word's producing operands.
    /// This declaration-time reading borrows the zero-motion word; it publishes no learned
    /// covector and retains no word. A nonlinear receiving declaration uses these rows only
    /// as a tangent at rest, never as a global linear response map.
    pub(crate) fn anchor_differential(
        &self,
        anchors: Vec<Option<Vec<Rat>>>,
        receiving: usize,
    ) -> Result<ChangeCovector, HnnError> {
        if self.operands().lattice().is_some() {
            return Err(HnnError::Shape {
                what: "an exact word for a declaration-time anchor differential",
                expected: 0,
                found: 1,
            });
        }
        if anchors.len() != self.recorded()?.len() {
            return Err(HnnError::Shape {
                what: "one anchor covector slot per junction step of the word",
                expected: self.recorded()?.len(),
                found: anchors.len(),
            });
        }
        Ok(reverse_core(self, anchors, receiving, None)?.1)
    }

    /// **The word's return over its own per-tick waves** (module header). `map` is the receiving
    /// map `R` and `lift` the receiving ring's lift `τ_R` the read used. Crate-private (G14): its
    /// operands are bound by the comparison owner that calls it.
    pub(crate) fn pull_back(
        self,
        covector: &RatioCovector,
        map: &ExactRatMatrix,
        lift: &BigInt,
        phases: &ReceivingPhases,
    ) -> Result<WordReturn, HnnError> {
        let ring_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.ring_return", None);
        let rings = self.ring_returns(covector)?;
        drop(ring_cost);
        let _reverse_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.reverse", None);
        if self.is_recorded() {
            return recorded_return(&self, covector, lift, phases, rings);
        }
        let mut back = reverse(&self, covector, map, lift, phases, None)?.0;
        back.rings = rings;
        Ok(back)
    }

    /// The same receiving return, retaining its complete opening dual. A held-material
    /// continuation pairs it with the carried first variation before discarding this Word.
    /// This adds no backward replay and supplies no finite-deposition certificate. Crate-private
    /// (G14), as [`Word::pull_back`].
    pub(crate) fn pull_back_full(
        self,
        covector: &RatioCovector,
        map: &ExactRatMatrix,
        lift: &BigInt,
        phases: &ReceivingPhases,
    ) -> Result<(WordReturn, ChangeCovector), HnnError> {
        reverse(&self, covector, map, lift, phases, None)
    }

    /// [definition; agent-inferred, October 10; the held-carry record §7j] **The return through the
    /// World port**: [`Self::pull_back_full`] with the World's transpose joined at every source
    /// return ([`WorldAdjoint`]), so the covector that reaches each family is the comparison's
    /// through both paths, the native read and the World's observed face.
    pub(crate) fn pull_back_world(
        &self,
        covector: &RatioCovector,
        map: &ExactRatMatrix,
        lift: &BigInt,
        phases: &ReceivingPhases,
        world: &WorldAdjoint,
    ) -> Result<(WordReturn, ChangeCovector), HnnError> {
        reverse(self, covector, map, lift, phases, Some(world))
    }

    /// [definition; agent-inferred] **A continuing word's return** (U6's native generation; its
    /// consumer, the linear readout, retired September 30, batch H): the same reverse sweep over
    /// the word's own per-tick waves, the transpose of the linear map each tick executed at its
    /// fixed operands, read from two sources. `anchors` holds, per junction step, the covector on
    /// the receiving ring `receiving`'s anchor at that step (a section's station reads, already
    /// pulled back through its receiving map and phase bindings); `end` is the covector on the
    /// change the word ends with, which a word that ended at a last junction does not continue
    /// (refused there). It returns the word's return (its
    /// `reads` empty: the caller holds the stations' reads) and the covector on the word's opening
    /// change, which the previous word of the refinement reads as its `end`. The word is consumed
    /// (guard 2).
    pub fn pull_back_continuing(
        self,
        anchors: Vec<Option<Vec<Rat>>>,
        receiving: usize,
        end: Option<&ChangeCovector>,
    ) -> Result<(WordReturn, ChangeCovector), HnnError> {
        if anchors.len() != self.recorded()?.len() {
            return Err(HnnError::Shape {
                what: "one anchor covector slot per junction step of the word",
                expected: self.recorded()?.len(),
                found: anchors.len(),
            });
        }
        reverse_core(&self, anchors, receiving, end)
    }

    /// The same producing reverse sweep with a covector at each reached ring/crossing.
    /// An observer first transposes its own fixed receiving map onto these anchors. The
    /// returned change includes storage, arrivals and contact state, not only source storage.
    /// Material ticks here differentiate the Word at fixed observer coefficients; an observer
    /// depending on material must supply its coefficient derivative before depositing them.
    pub(crate) fn pull_back_joined(
        self,
        anchors: Vec<Vec<Option<Vec<Rat>>>>,
    ) -> Result<(WordReturn, ChangeCovector), HnnError> {
        reverse_core_joined(&self, anchors, None, None)
    }

    /// Declaration/control differential of the same joined anchors, with no retained Word.
    pub(crate) fn anchor_differential_joined(
        &self,
        anchors: Vec<Vec<Option<Vec<Rat>>>>,
    ) -> Result<ChangeCovector, HnnError> {
        if self.operands().lattice().is_some() {
            return Err(HnnError::Unadmitted {
                reason: "an exact Word for a joined receiving differential",
            });
        }
        Ok(reverse_core_joined(self, anchors, None, None)?.1)
    }
}

fn zeros(n: usize) -> Vec<Rat> {
    vec![Rat::zero(); n]
}

/// **Split at the transients' lattice with error feedback**, or leave the image under the exact
/// law: the carried covector and the next remainders (Lean `HNN/LatticeWord.feedback_tick`).
fn split(lattice: Option<&Lattice>, image: Vec<Rat>, remainder: &[Rat]) -> (Vec<Rat>, Vec<Rat>) {
    match lattice {
        Some(lattice) => {
            let mut next = remainder.to_vec();
            let carried = carry(lattice, &image, &mut next);
            (carried, next)
        }
        None => (image, remainder.to_vec()),
    }
}

/// The adjoint's carried remainders, one per covector coordinate it carries.
struct Adjoint {
    storage: Vec<Vec<Rat>>,
    arrivals: Vec<[Vec<Rat>; 2]>,
    displacement: Vec<Vec<Rat>>,
    rate: Vec<Vec<Rat>>,
    elements: Vec<Vec<Rat>>,
    resonator_drive: Vec<Vec<Rat>>,
    resonator_rate: Vec<Vec<Rat>>,
    resonator_solve: Vec<Vec<Rat>>,
    resonator_state: Vec<Option<[Vec<Rat>; 2]>>,
    zetas: Vec<Vec<Rat>>,
    solved: Vec<Vec<Rat>>,
    /// The receiving anchor's covector `P^(−τ)Rᵀg_j`, the return's source, carried from epoch to
    /// epoch in reverse.
    reads: Vec<Vec<Rat>>,
}

impl Adjoint {
    fn released(&self) -> Remainders {
        Remainders::of(
            self.storage
                .iter()
                .chain(&self.displacement)
                .chain(&self.rate)
                .chain(&self.elements)
                .chain(&self.resonator_drive)
                .chain(&self.resonator_rate)
                .chain(&self.resonator_solve)
                .chain(
                    self.resonator_state
                        .iter()
                        .filter_map(Option::as_ref)
                        .flatten(),
                )
                .chain(&self.zetas)
                .chain(&self.solved)
                .chain(&self.reads)
                .flatten()
                .chain(self.arrivals.iter().flatten().flatten()),
        )
    }
}

/// One element's reverse step: its wave and contrast covectors, its tick, and its adjoint's next
/// remainder.
type ElementReverse = (Vec<Rat>, Vec<Rat>, ElementTick, Vec<Rat>);

/// A loaded resonator's return to its element drive and preceding mode state.
type ResonatorReverse = (Vec<Rat>, [Vec<Rat>; 2], ResonatorTick, [Vec<Rat>; 5]);

/// One transit's reverse step: its two ends' outgoing covectors, its previous state covectors, its
/// conductance term, its tick and its three next remainders (`ζ̄`, `r̄`, and the state's pair).
type TransitReverse = (
    [(usize, usize, Vec<Rat>); 2],
    Vec<Rat>,
    Vec<Rat>,
    Rat,
    TransitTick,
    (Vec<Rat>, Vec<Rat>, [Vec<Rat>; 2]),
);

/// One incident contact's part of a junction's reverse Swing: the contact, its slot, the arriving
/// covector, its remainder and the conductance term.
type Arriving = (usize, usize, Vec<Rat>, Vec<Rat>, Rat);

/// One junction's reverse Swing: its storage covector with its remainder, and each incident
/// contact's part.
type JunctionReverse = (Vec<Rat>, Vec<Rat>, Vec<Arriving>);

/// [definition; agent-inferred, October 10; the held-carry record §7j] **The World port's
/// transpose**: the located key's charts at the commit each source return read (index `t` for the
/// return at tick `t + 1`), and the observed face's covector on the World's state after each tick
/// (`Hᵀ φ_j` at a compared station's tick, else `None`). The reverse sweep then carries the
/// covector through the World instead of holding the returned wave exterior:
/// `s̄_r = Qᵀ λ_b + Gᵀ μ′`, `μ = Fᵀ μ′ + Pᵀ λ_b`.
#[derive(Clone, Debug)]
pub(crate) struct WorldAdjoint {
    pub(crate) ring: usize,
    /// `[F, G, P, Q]` per tick.
    pub(crate) charts: Vec<[ExactRatMatrix; 4]>,
    pub(crate) face: Vec<Option<Vec<Rat>>>,
    pub(crate) extent: usize,
}

/// [definition; agent-inferred, October 10; the held-carry record §7j] **The World port of a
/// passage**: the source ring, the located key's charts `[F, G, P, Q]` at each tick's commit, and
/// the key's declared face's linear part `H` (the face is affine in the World's state). With a
/// comparison's covector it forms the [`WorldAdjoint`]: at each compared station's tick, the observed
/// face's covector `Hᵀ φ_j`, `φ_j = −Im g_j` on the imaginary logit entries (series (5)'s observed
/// phase, with its sign) and `0` on the real ones.
#[derive(Clone, Debug)]
pub(crate) struct WorldPort {
    pub(crate) ring: usize,
    pub(crate) charts: Vec<[ExactRatMatrix; 4]>,
    pub(crate) face: ExactRatMatrix,
    pub(crate) extent: usize,
}

impl WorldPort {
    pub(crate) fn adjoint(
        &self,
        covector: &RatioCovector,
        phases: &ReceivingPhases,
        compared: &[bool],
    ) -> Result<WorldAdjoint, HnnError> {
        let steps = self.charts.len();
        let transpose = self.face.transpose()?;
        let mut face: Vec<Option<Vec<Rat>>> = vec![None; steps];
        for (j, epoch) in phases.epochs().enumerate() {
            if !compared.get(j).copied().unwrap_or(false) {
                continue;
            }
            let g = covector.logits().get(j).ok_or(HnnError::Shape {
                what: "a covector entry per compared station",
                expected: phases.aperture(),
                found: covector.logits().len(),
            })?;
            let phi: Vec<Rat> = g
                .iter()
                .enumerate()
                .map(|(i, x)| if i % 2 == 1 { -x.clone() } else { Rat::zero() })
                .collect();
            let t = epoch.checked_sub(1).ok_or(HnnError::Unadmitted {
                reason: "a compared station reads after a World step",
            })?;
            let slot = face.get_mut(t).ok_or(HnnError::WordEnded { ticks: steps })?;
            let pulled = transpose.apply(&phi)?;
            *slot = Some(match slot.take() {
                Some(held) => add(&held, &pulled),
                None => pulled,
            });
        }
        Ok(WorldAdjoint {
            ring: self.ring,
            charts: self.charts.clone(),
            face,
            extent: self.extent,
        })
    }
}

/// The receiving normal law's reached samples from its actual producing reads. A read's
/// covector has the ratio-gradient sign, so the normal sample carries its negative as descent.
/// One-hot comparisons need no mass reconstruction beyond their existing native face contract.
/// Soft observed-face consumers attach the actual produced masses before publication.
pub(crate) fn receiving_normal_samples(reads: &[(Vec<Rat>, Vec<Rat>)]) -> Vec<Sample> {
    reads.iter().map(|(feature, gradient)| Sample {
        weight: Rat::one(),
        feature: feature.clone(),
        covector: gradient.iter().map(|value| -value).collect(),
        masses: None,
    }).collect()
}

/// [definition; agent-inferred, October 12; the ring columns record §5f, §5h, §5m; R6's M2b] **A recorded
/// Word's return, built forward.** A recorded Word has no reverse (its circulator's conditional transpose
/// is not built), so its return carries what the forward owners give, from the ring population that rode
/// it (the recorded ring's material excluded, its element output absorbed):
/// - the rings' element families and the free loaded rings' gains;
/// - the covector on every ring's opening storage, which the source ports and the moment read: the
///   adjoint-only sweep's covector at the opening;
/// - the contacts' transit ticks (the executed point read live, the covector `r̄_t` from the sweep) and
///   their conductance covectors (each junction's executed drop paired with the sweep's anchor covector);
/// - the receiving reads `(P^τ v_R(e_j), g_j)`, from its own stations.
/// Refused unless a ring population rode the Word.
fn recorded_return(
    word: &Word<'_>,
    covector: &RatioCovector,
    lift: &BigInt,
    phases: &ReceivingPhases,
    rings: Option<crate::hnn::word::variation::ring::RingReturns>,
) -> Result<WordReturn, HnnError> {
    let rings = rings.ok_or(HnnError::Unadmitted {
        reason: "a recorded Word's return is built forward by the ring population that rode it",
    })?;
    let field = word.field();
    if covector.logits().len() != phases.aperture() {
        return Err(HnnError::Shape {
            what: "covector phases against the aperture",
            expected: phases.aperture(),
            found: covector.logits().len(),
        });
    }
    let receiving = phases.ring();
    let receiving_ring = field.ring(receiving);
    let mut reads = Vec::with_capacity(phases.aperture());
    for (j, epoch) in phases.epochs().enumerate() {
        let anchor = word.anchor(epoch, receiving).ok_or(HnnError::WordEnded {
            ticks: word.recorded()?.len(),
        })?;
        reads.push((receiving_ring.rotate(anchor, lift), covector.logits()[j].clone()));
    }
    Ok(WordReturn {
        opening: rings.opening.clone(),
        elements: vec![Vec::new(); field.rings().len()],
        transits: rings.transits.clone(),
        resonators: vec![Vec::new(); field.rings().len()],
        conductance: rings.conductance.clone(),
        reads,
        released: Remainders::of(std::iter::empty()),
        binding: None,
        rings: Some(rings),
    })
}

fn reverse(
    word: &Word<'_>,
    covector: &RatioCovector,
    map: &ExactRatMatrix,
    lift: &BigInt,
    phases: &ReceivingPhases,
    world: Option<&WorldAdjoint>,
) -> Result<(WordReturn, ChangeCovector), HnnError> {
    let field = word.field();
    let steps = word.recorded()?.len();
    if steps != phases.junction_steps() {
        return Err(HnnError::Shape {
            what: "the word's junction steps against its receiving phases",
            expected: phases.junction_steps(),
            found: steps,
        });
    }
    if covector.logits().len() != phases.aperture() {
        return Err(HnnError::Shape {
            what: "covector phases against the aperture",
            expected: phases.aperture(),
            found: covector.logits().len(),
        });
    }
    let receiving = phases.ring();
    let receiving_ring = field.ring(receiving);
    let map_t = map.transpose()?;
    // The anchor covector of each receiving epoch: P^(−τ) Rᵀ g_j.
    let mut reads = Vec::with_capacity(phases.aperture());
    let mut read_covector: Vec<Option<Vec<Rat>>> = vec![None; steps];
    for (j, epoch) in phases.epochs().enumerate() {
        let gradient = covector.logits()[j].clone();
        let pulled = apply_rows(&map_t, &gradient)?;
        read_covector[epoch] = Some(receiving_ring.rotate(&pulled, &-lift));
        let anchor = word
            .anchor(epoch, receiving)
            .ok_or(HnnError::WordEnded { ticks: steps })?;
        reads.push((receiving_ring.rotate(anchor, lift), gradient));
    }
    let anchors = read_covector
        .into_iter()
        .map(|seed| {
            let mut joined = vec![None; field.rings().len()];
            joined[receiving] = seed;
            joined
        })
        .collect();
    let (mut back, opening) = reverse_core_joined(word, anchors, None, world)?;
    back.reads = reads;
    Ok((back, opening))
}

/// [definition; agent-inferred, October 10; the held-carry record §7l] **The opening's crossing,
/// returned as the storage solve it is**: a Word that opens on a carry crossed at held momentum
/// (`C_a w_a = π_a`, [`crate::hnn::word::continuation::MaterialTangent::crossed_at_held_momentum`])
/// moves its opening rate with the storage, `C_a δw_a = −δC w_a`. With the opening covector `ū_a`
/// on that rate and `C_aᵀ z = ū_a`, the storage covector gains `∂ℓ/∂C = −z w_aᵀ`, the storage tick
/// term `2 r̄ (w − ω)ᵀ` of [`crate::hnn::reference::compose_contact`] at `r̄ = −z/2`, `w = w_a`,
/// `ω = 0`. It enters the storage family alone.
///
/// The solve is the crossing's own ([`crate::hnn::word`]'s `held_rate`), with its refusal: the
/// transit reads `w` only through `C w`, so `ū_a ∈ range C_aᵀ` and `z` is any point of its fibre
/// (`ker C_aᵀ` pairs to zero with every admitted target `−δC w_a ∈ range C_a`); a covector off that
/// range, or a target off `range C_a`, is refused as the crossing refuses a momentum.
///
/// Its normalization is the reached-contact metric's
/// ([`crate::hnn::word::variation::ReachedContactMetric`]): the opening columns' squared norm in
/// the native wave chart (`w/G_a`), one column `δw_a` per raw storage coordinate of the contact, and
/// the opening dual's l1 bound in that chart (`|ū_a|·G_a`), read on the columns' support, the
/// contact's opening rate. Per contact whose opening rate and its covector are both nonzero:
/// `r̄ = −z/2`, `w_a` (the state before the contact's first transit) and the two metric terms.
pub(crate) struct OpeningCrossing {
    pub contact: usize,
    pub solved: Vec<Rat>,
    pub rate: Vec<Rat>,
    pub column_power: Rat,
    pub dual_bound: Rat,
}

pub(crate) fn opening_crossings(
    word: &Word<'_>,
    theta: &Constitution,
    opening: &ChangeCovector,
    back: &WordReturn,
) -> Result<Vec<OpeningCrossing>, HnnError> {
    use crate::hnn::word::continuation::MaterialDirection;
    use crate::hnn::word::variation::ContactCoordinate;
    let field = word.field();
    let half = Rat::new(BigInt::from(-1), BigInt::from(2));
    let mut crossings = Vec::new();
    for (a, contact) in word.operands().contacts().iter().enumerate() {
        let Some(first) = back.transits[a].first() else {
            continue;
        };
        let (rate, covector) = (&first.rate, &opening.states[a][1]);
        if rate.iter().all(Zero::is_zero) || covector.iter().all(Zero::is_zero) {
            continue;
        }
        let (storage, _, _) = contact.forms();
        let (z, _) = storage
            .transpose()?
            .preimage_fibre(covector)?
            .ok_or(HnnError::HeldMomentum { contact: a })?;
        let conductance = contact.conductance();
        let factor = theta.contact_storage(a);
        let mut column_power = Rat::zero();
        for row in 0..factor.rows() {
            for column in 0..factor.columns() {
                let coordinate = ContactCoordinate {
                    contact: a,
                    family: 0,
                    row,
                    column,
                };
                let direction = MaterialDirection::of_coordinate(field, theta, &coordinate)?;
                let Some(delta) = direction.storage else {
                    continue;
                };
                let target: Vec<Rat> = delta.apply(rate)?.into_iter().map(|x| -x).collect();
                if target.iter().all(Zero::is_zero) {
                    continue;
                }
                let (jump, _) = storage
                    .preimage_fibre(&target)?
                    .ok_or(HnnError::HeldMomentum { contact: a })?;
                column_power += jump
                    .iter()
                    .map(|x| (x / conductance) * (x / conductance))
                    .sum::<Rat>();
            }
        }
        crossings.push(OpeningCrossing {
            contact: a,
            solved: z.iter().map(|x| x * &half).collect(),
            rate: rate.clone(),
            column_power,
            dual_bound: covector.iter().map(|x| (x * conductance).abs()).sum(),
        });
    }
    Ok(crossings)
}

/// **The reverse sweep** over a word's own per-tick waves (module header, "The word's return"):
/// from the covector on the receiving ring's anchor at each junction step (`read_covector`, carried
/// on the transients' lattice as it enters) and, for a word that did not end at a last junction,
/// the covector on its end change (`end`, a continuing word's). Every step of a
/// word that ended at its last junction but that last one reverses its element, loaded resonator
/// and transit; every step of a continuing word does. Returns the word's return (its `reads`
/// empty) and the covector on the word's opening change.
fn reverse_core(
    word: &Word<'_>,
    read_covector: Vec<Option<Vec<Rat>>>,
    receiving: usize,
    end: Option<&ChangeCovector>,
) -> Result<(WordReturn, ChangeCovector), HnnError> {
    let rings = word.field().rings().len();
    if receiving >= rings {
        return Err(HnnError::RingOutside {
            ring: receiving,
            rings,
        });
    }
    let anchors = read_covector.into_iter().map(|seed| {
        let mut joined = vec![None; rings];
        joined[receiving] = seed;
        joined
    }).collect();
    reverse_core_joined(word, anchors, end, None)
}

fn reverse_core_joined(
    word: &Word<'_>,
    mut read_covector: Vec<Vec<Option<Vec<Rat>>>>,
    end: Option<&ChangeCovector>,
    world: Option<&WorldAdjoint>,
) -> Result<(WordReturn, ChangeCovector), HnnError> {
    crate::hnn::word::work::reached(crate::hnn::word::work::Event::ReturnAttempt);
    // A recording's circulator disconnects the loaded drive from the element output that this
    // return credits; its exact conditional transpose is not built (`word::recording`).
    word.admit_unrecorded(
        "the loaded return into the element output, which a recording disconnects (its conditional transpose is owed)",
    )?;
    // The reverse sweep reads every tick's passage, which a live Word does not keep.
    if !word.keeps_record() {
        return Err(HnnError::Unadmitted {
            reason: "the reverse sweep reads a recording Word's passage; a live Word keeps none",
        });
    }
    let field = word.field();
    let operands = word.operands();
    let records = word.recorded()?;
    let steps = records.len();
    if read_covector.len() != steps || read_covector.iter().any(|at| {
        at.len() != field.rings().len() || at.iter().zip(field.rings()).any(|(seed, ring)| {
            seed.as_ref().is_some_and(|seed| seed.len() != ring.width())
        })
    }) {
        return Err(HnnError::Unadmitted {
            reason: "one matched anchor covector slot per executed crossing and ring",
        });
    }
    if end.is_some() && word.is_ended() {
        return Err(HnnError::WordEnded { ticks: steps });
    }
    let lattice = operands.lattice().map(|word| word.transient());
    let h = operands.step().clone();
    let rings = operands.rings();
    let contacts = operands.contacts();
    let widths: Vec<usize> = field.rings().iter().map(|ring| ring.width()).collect();
    let rest_storage: Vec<Vec<Rat>> = widths.iter().map(|n| zeros(*n)).collect();
    let rest_arrivals: Vec<[Vec<Rat>; 2]> = contacts
        .iter()
        .map(|contact| {
            let (from, to) = contact.ends();
            [zeros(widths[from]), zeros(widths[to])]
        })
        .collect();
    let rest_states: Vec<Vec<Rat>> = contacts
        .iter()
        .map(|contact| zeros(contact.width()))
        .collect();
    let rest_resonators: Vec<Option<[Vec<Rat>; 2]>> = operands
        .resonators()
        .iter()
        .map(|resonator| {
            resonator
                .as_ref()
                .map(|r| [zeros(r.width()), zeros(r.width())])
        })
        .collect();
    // The covector on the end change seeds the sweep; a word that ended opens it at zero.
    let (mut storage_bar, mut arrival_bar, mut displacement_bar, mut rate_bar) = match end {
        Some(end) => {
            let shaped = end.storage.len() == widths.len()
                && end.storage.iter().zip(&widths).all(|(x, n)| x.len() == *n)
                && end.arrivals.len() == contacts.len()
                && end.states.len() == contacts.len()
                && end.resonators.len() == widths.len();
            if !shaped {
                return Err(HnnError::Shape {
                    what: "a covector on a word's end change",
                    expected: widths.len(),
                    found: end.storage.len(),
                });
            }
            (
                end.storage.clone(),
                end.arrivals.clone(),
                end.states.iter().map(|state| state[0].clone()).collect(),
                end.states.iter().map(|state| state[1].clone()).collect(),
            )
        }
        None => (
            rest_storage.clone(),
            rest_arrivals.clone(),
            rest_states.clone(),
            rest_states.clone(),
        ),
    };
    let mut carried = Adjoint {
        storage: rest_storage.clone(),
        arrivals: rest_arrivals.clone(),
        displacement: rest_states.clone(),
        rate: rest_states.clone(),
        elements: rest_storage.clone(),
        resonator_drive: rest_storage.clone(),
        resonator_rate: rest_storage.clone(),
        resonator_solve: rest_storage.clone(),
        resonator_state: rest_resonators.clone(),
        zetas: rest_states.clone(),
        solved: rest_states.clone(),
        reads: rest_storage.clone(),
    };
    let mut conductance = vec![Rat::zero(); contacts.len()];
    let mut elements: Vec<Vec<ElementTick>> = vec![Vec::new(); rings.len()];
    let mut resonator_ticks: Vec<Vec<ResonatorTick>> = vec![Vec::new(); rings.len()];
    let mut transits: Vec<Vec<TransitTick>> = vec![Vec::new(); contacts.len()];
    let mut resonator_state_bar: Vec<Option<[Vec<Rat>; 2]>> = match end {
        Some(end) => end
            .resonators
            .iter()
            .zip(&rest_resonators)
            .map(|(covector, rest)| match (covector, rest) {
                (Some(covector), Some(_)) => Some(covector.clone()),
                (_, rest) => rest.clone(),
            })
            .collect(),
        None => rest_resonators.clone(),
    };
    // The World's covector after the sweep's current tick (§7j): zero after the last.
    if let Some(world) = world
        && (world.charts.len() != steps || world.face.len() != steps)
    {
        return Err(HnnError::Shape {
            what: "the World port's charts and face covectors, one per executed tick",
            expected: steps,
            found: world.charts.len(),
        });
    }
    let mut world_bar = world.map(|w| zeros(w.extent));
    for t in (0..steps).rev() {
        let record = &records[t];
        // The step's junctions, read from its own record at the anchors the word carried: the
        // rings run together.
        let junctions: Vec<_> = indexed(rings.len(), |r| {
            let incoming: Vec<&[Rat]> = operands
                .incident(r)
                .iter()
                .map(|&a| record.arrivals[a][operands.end_slot(a, r)].as_slice())
                .collect();
            Ok::<_, HnnError>(scattering_about(
                record.anchors[r].clone(),
                &record.storage[r],
                &incoming,
            ))
        })?;
        let mut wave_bar: Vec<Vec<Rat>> = widths.iter().map(|n| zeros(*n)).collect();
        let mut contrast_bar = wave_bar.clone();
        let mut outgoing_bar: Vec<Vec<Vec<Rat>>> = (0..rings.len())
            .map(|r| {
                operands
                    .incident(r)
                    .iter()
                    .map(|_| zeros(widths[r]))
                    .collect()
            })
            .collect();
        let (mut displacement_prev, mut rate_prev) = (displacement_bar.clone(), rate_bar.clone());
        let mut resonator_state_prev = resonator_state_bar.clone();
        // A word that ended stopped after its last junction; a continuing word's every step is a
        // full tick.
        if t + 1 < steps || !word.is_ended() {
            // The actual exterior returned wave is held in this R-only conditional return.
            // Reverse its overwrite before the native element/loaded stage. No World adjoint
            // or full material derivative is inferred from this conditional source costate.
            if let (Some(world), Some(mu)) = (world, world_bar.as_mut())
                && let Some(face) = &world.face[t]
            {
                *mu = add(mu, face);
            }
            for returned in word.source_returns().iter().filter(|returned| returned.tick == t + 1) {
                match (world, world_bar.as_mut()) {
                    (Some(world), Some(mu)) if world.ring == returned.ring => {
                        // [§7j] Through the World port: the returned wave b = P ξ + Q a overwrote
                        // the emitted wave a, and ξ′ = F ξ + G a.
                        let [f, g, p, q] = &world.charts[t];
                        let lambda = storage_bar[returned.ring].clone();
                        let emitted = add(
                            &q.transpose()?.apply(&lambda)?,
                            &g.transpose()?.apply(mu)?,
                        );
                        *mu = add(&f.transpose()?.apply(mu)?, &p.transpose()?.apply(&lambda)?);
                        storage_bar[returned.ring] = emitted;
                    }
                    _ => storage_bar[returned.ring].fill(Rat::zero()),
                }
            }
            // Reverse the loaded storage-port stage first. Its drive covector then enters the
            // element transpose, so the junction and contact receive the complete loaded path.
            let loaded = indexed(rings.len(), |r| {
                let Some(resonator) = operands.resonators()[r].as_ref() else {
                    return Ok::<Option<ResonatorReverse>, HnnError>(None);
                };
                let trajectory = word.resonances()[r].as_ref().ok_or(HnnError::Realization {
                    what: "a declared resonator trajectory in the word",
                })?;
                let step = trajectory
                    .steps
                    .get(t)
                    .ok_or(HnnError::WordEnded { ticks: steps })?;
                let state_bar = resonator_state_prev[r].as_ref().ok_or(HnnError::Shape {
                    what: "loaded resonator state covectors",
                    expected: 1,
                    found: 0,
                })?;
                let nonlinear = resonator.material().saturation().is_some();
                let velocity_factor = if nonlinear { integer(1) } else { integer(2) };
                let z_image = entries(widths[r], |i| {
                    &h * &state_bar[0][i] + &velocity_factor * &state_bar[1][i]
                        - integer(2) / resonator.admittance() * &storage_bar[r][i]
                });
                let (zbar, zbar_remainder) =
                    split(lattice.as_ref(), z_image, &carried.resonator_rate[r]);
                let image = resonator.solve_transpose(step.phase, &zbar)?;
                let (solved, solved_remainder) =
                    split(lattice.as_ref(), image, &carried.resonator_solve[r]);
                let drive_image = entries(widths[r], |i| &storage_bar[r][i] + &h * &solved[i]);
                let (drive, drive_remainder) =
                    split(lattice.as_ref(), drive_image, &carried.resonator_drive[r]);
                let capacity = resonator.material().forms().0;
                // The Hessian is read at the displacement that produced this tick, with its
                // own executed transpose solve. The nonlinear kick has w'=omega, not 2omega-w.
                let hessian = resonator.force_hessian(step.phase, &step.input[0])?;
                let u_image = sub(&state_bar[0], &scale(&h, &apply_rows(&hessian, &solved)?));
                let capacity_return = apply_rows(capacity, &solved)?;
                let w_image = if nonlinear {
                    capacity_return
                } else {
                    add(
                        &scale(&integer(-1), &state_bar[1]),
                        &scale(&integer(2), &capacity_return),
                    )
                };
                let (u_bar, u_remainder) = split(
                    lattice.as_ref(),
                    u_image,
                    &carried.resonator_state[r].as_ref().expect("declared state")[0],
                );
                let (w_bar, w_remainder) = split(
                    lattice.as_ref(),
                    w_image,
                    &carried.resonator_state[r].as_ref().expect("declared state")[1],
                );
                Ok(Some((
                    drive,
                    [u_bar, w_bar],
                    ResonatorTick {
                        ring: r,
                        tick: t,
                        phase: step.phase,
                        drive: step.drive.clone(),
                        displacement: step.input[0].clone(),
                        velocity: step.input[1].clone(),
                        rate: step.rate.clone(),
                        solved: solved.clone(),
                        output: step.output.clone(),
                    },
                    [
                        zbar_remainder,
                        solved_remainder,
                        drive_remainder,
                        u_remainder,
                        w_remainder,
                    ],
                )))
            })?;
            let mut element_output_bar = storage_bar.clone();
            for (r, item) in loaded.into_iter().enumerate() {
                if let Some((drive, state, tick, [z, solved, drive_rem, u, w])) = item {
                    element_output_bar[r] = drive;
                    resonator_state_prev[r] = Some(state);
                    resonator_ticks[r].push(tick);
                    carried.resonator_rate[r] = z;
                    carried.resonator_solve[r] = solved;
                    carried.resonator_drive[r] = drive_rem;
                    carried.resonator_state[r] = Some([u, w]);
                }
            }
            resonator_state_bar = resonator_state_prev.clone();
            // Each element's reverse step reads the covector on its executed output and remainder
            // through its chart transpose, then writes only its own junction slot.
            let reversed = indexed(rings.len(), |r| {
                let image = rings[r].solve_transpose(&element_output_bar[r])?;
                let (adjoint, remainder) = split(lattice.as_ref(), image, &carried.elements[r]);
                let wave = sub(&scale(&integer(2), &adjoint), &element_output_bar[r]);
                let contrast = rings[r].contrast_transpose(&adjoint);
                Ok::<ElementReverse, HnnError>((
                    wave,
                    contrast,
                    ElementTick {
                        tick: t,
                        midpoint: record.midpoints[r].clone(),
                        adjoint,
                        contrast: junctions[r].contrast.clone(),
                    },
                    remainder,
                ))
            })?;
            for (r, (wave, contrast, tick, remainder)) in reversed.into_iter().enumerate() {
                wave_bar[r] = wave;
                contrast_bar[r] = contrast;
                elements[r].push(tick);
                carried.elements[r] = remainder;
            }
            // Each transit's reverse step reads its own covectors, record and remainders through
            // its executed solve's transpose, and writes only its own slots (its two outgoing
            // covectors, its previous state covectors, its conductance term, its remainders): the
            // contacts run together, and the conductance terms are added afterwards in contact
            // order.
            let transited = indexed(contacts.len(), |a| {
                let contact = &contacts[a];
                let (from, to) = contact.ends();
                let position = |ring: usize| {
                    operands
                        .incident(ring)
                        .iter()
                        .position(|&b| b == a)
                        .expect("a contact is incident to its ends")
                };
                let (from_position, to_position) = (position(from), position(to));
                let (select_from, select_to) = contact.selection();
                let channel = select_from.len().min(select_to.len());
                let g = contact.conductance();
                let midpoint = &record.rates[a];
                // ζ̄ = (G/h) w̄′ + (G/2) ū′ + (ā′_h − ā′_g)/h on the channel: the transpose of
                // w′ = (G/h)ζ − w, u′ = u + (G/2)ζ, a′ = α ∓ ζ/h.
                let exchange_bar: Vec<Rat> = entries(channel, |k| {
                    &arrival_bar[a][1][select_to[k]] - &arrival_bar[a][0][select_from[k]]
                });
                let (rate_gain, shift_gain) = (g / &h, g / integer(2));
                let zeta_image = entries(channel, |k| {
                    &rate_gain * &rate_bar[a][k]
                        + &shift_gain * &displacement_bar[a][k]
                        + &exchange_bar[k] / &h
                });
                let (zeta_bar, zeta_remainder) =
                    split(lattice.as_ref(), zeta_image, &carried.zetas[a]);
                let (solved, solved_remainder) = split(
                    lattice.as_ref(),
                    contact.solve_transpose(&zeta_bar)?,
                    &carried.solved[a],
                );
                let pushed = entries(solved.len(), |k| &h * &solved[k]);
                let pushed_at = |selection: &[usize], width: usize| {
                    let mut at = vec![None; width];
                    let paired = channel.min(pushed.len());
                    for (k, &coordinate) in selection.iter().enumerate().take(paired) {
                        at[coordinate] = Some(k);
                    }
                    at
                };
                let (from_at, to_at) = (
                    pushed_at(select_from, arrival_bar[a][0].len()),
                    pushed_at(select_to, arrival_bar[a][1].len()),
                );
                let from_bar = entries(from_at.len(), |i| match from_at[i] {
                    Some(k) => &arrival_bar[a][0][i] + &pushed[k],
                    None => arrival_bar[a][0][i].clone(),
                });
                let to_bar = entries(to_at.len(), |j| match to_at[j] {
                    Some(k) => &arrival_bar[a][1][j] - &pushed[k],
                    None => arrival_bar[a][1][j].clone(),
                });
                let (storage_form, stiffness_form, _) = contact.forms();
                let (stored, stiffened) = (
                    apply_rows(storage_form, &solved)?,
                    apply_rows(stiffness_form, &solved)?,
                );
                let rate_image = entries(rate_bar[a].len().min(stored.len()), |k| {
                    -&rate_bar[a][k] + integer(2) * &stored[k]
                });
                let displacement_image =
                    entries(displacement_bar[a].len().min(stiffened.len()), |k| {
                        &displacement_bar[a][k] - &h * &stiffened[k]
                    });
                let (rate, rate_remainder) = split(lattice.as_ref(), rate_image, &carried.rate[a]);
                let (displacement, displacement_remainder) = split(
                    lattice.as_ref(),
                    displacement_image,
                    &carried.displacement[a],
                );
                let term = crate::hnn::propagation::transit_conductance_covector(
                    g,
                    &h,
                    &solved,
                    &exchange_bar,
                    midpoint,
                );
                Ok::<TransitReverse, HnnError>((
                    [(from, from_position, from_bar), (to, to_position, to_bar)],
                    rate,
                    displacement,
                    term,
                    TransitTick {
                        tick: t,
                        solved,
                        displacement: record.states[a][0].clone(),
                        rate: record.states[a][1].clone(),
                        midpoint: midpoint.clone(),
                    },
                    (
                        zeta_remainder,
                        solved_remainder,
                        [displacement_remainder, rate_remainder],
                    ),
                ))
            })?;
            for (a, (ends, rate, displacement, term, tick, remainders)) in
                transited.into_iter().enumerate()
            {
                for (ring, position, covector) in ends {
                    outgoing_bar[ring][position] = covector;
                }
                rate_prev[a] = rate;
                displacement_prev[a] = displacement;
                conductance[a] += term;
                transits[a].push(tick);
                let (zeta, solved, [displacement_remainder, rate_remainder]) = remainders;
                carried.zetas[a] = zeta;
                carried.solved[a] = solved;
                carried.displacement[a] = displacement_remainder;
                carried.rate[a] = rate_remainder;
            }
        }
        // Each junction's reverse Swing reads only its own covectors, record and remainders
        // through its executed weights, and writes only its own storage covector, its own arriving
        // slots, its remainders and its conductance terms: the rings run together, and the
        // conductance terms are added afterwards in ring, then incidence, order.
        // The return's source enters at the receiving anchor on the transients' lattice.
        let read_carried: Vec<_> = read_covector[t].iter_mut().enumerate().map(|(r, seed)| {
            seed.take().map(|image| {
                let (read, remainder) = split(lattice.as_ref(), image, &carried.reads[r]);
                carried.reads[r] = remainder;
                read
            })
        }).collect();
        let (arrival_carried, storage_carried) = (&carried.arrivals, &carried.storage);
        let swung = indexed(rings.len(), |r| {
            let junction = &junctions[r];
            let read = read_carried[r].as_ref();
            let incident = operands.incident(r);
            let weights = operands.weights(r);
            let total = incident
                .iter()
                .fold(rings[r].admittance().clone(), |sum, &a| {
                    sum + contacts[a].conductance()
                });
            // Each coordinate of the junction's reverse Swing reads only that coordinate of its
            // covectors: the coordinates run together.
            let coordinates = entries(widths[r], |i| {
                let mut anchor = integer(2) * &wave_bar[r][i] + &contrast_bar[r][i];
                for outgoing in &outgoing_bar[r] {
                    anchor += integer(2) * &outgoing[i];
                }
                if let Some(read) = read {
                    anchor += &read[i];
                }
                let storage = &weights[0] * &anchor - (&wave_bar[r][i] + &contrast_bar[r][i]);
                let arriving: Vec<Rat> = weights[1..]
                    .iter()
                    .zip(&outgoing_bar[r])
                    .map(|(gain, outgoing)| gain * &anchor - &outgoing[i])
                    .collect();
                (anchor, storage, arriving)
            });
            let mut anchor_bar = Vec::with_capacity(coordinates.len());
            let mut storage = Vec::with_capacity(coordinates.len());
            let mut covectors: Vec<Vec<Rat>> = vec![Vec::with_capacity(widths[r]); incident.len()];
            for (anchor, stored, arriving) in coordinates {
                anchor_bar.push(anchor);
                storage.push(stored);
                for (covector, value) in covectors.iter_mut().zip(arriving) {
                    covector.push(value);
                }
            }
            let (storage, storage_remainder) =
                split(lattice.as_ref(), storage, &storage_carried[r]);
            let arriving: Vec<Arriving> = incident
                .iter()
                .zip(covectors)
                .map(|(&a, covector)| {
                    let slot = operands.end_slot(a, r);
                    let (covector, remainder) =
                        split(lattice.as_ref(), covector, &arrival_carried[a][slot]);
                    // The conductance's covector at the executed node potential (Lean
                    // `HNN/Word.executed_conductance_return`).
                    let term = conductance_covector(
                        &anchor_bar,
                        &record.arrivals[a][slot],
                        &junction.anchor,
                        &total,
                    );
                    (a, slot, covector, remainder, term)
                })
                .collect();
            Ok::<JunctionReverse, HnnError>((storage, storage_remainder, arriving))
        })?;
        let mut storage_next: Vec<Vec<Rat>> = Vec::with_capacity(rings.len());
        let mut arrival_next = arrival_bar.clone();
        for (r, (storage, storage_remainder, arriving)) in swung.into_iter().enumerate() {
            storage_next.push(storage);
            carried.storage[r] = storage_remainder;
            for (a, slot, covector, remainder, term) in arriving {
                arrival_next[a][slot] = covector;
                carried.arrivals[a][slot] = remainder;
                conductance[a] += term;
            }
        }
        storage_bar = storage_next;
        arrival_bar = arrival_next;
        displacement_bar = displacement_prev;
        rate_bar = rate_prev;
    }
    for ticks in &mut elements {
        ticks.reverse();
    }
    for ticks in &mut transits {
        ticks.reverse();
    }
    for ticks in &mut resonator_ticks {
        ticks.reverse();
    }
    let opening = ChangeCovector {
        storage: storage_bar.clone(),
        arrivals: arrival_bar,
        states: displacement_bar
            .into_iter()
            .zip(rate_bar)
            .map(|(displacement, rate)| [displacement, rate])
            .collect(),
        resonators: resonator_state_bar,
    };
    crate::hnn::word::work::reached(crate::hnn::word::work::Event::Return);
    Ok((
        WordReturn {
            opening: storage_bar,
            elements,
            transits,
            resonators: resonator_ticks,
            conductance,
            reads: Vec::new(),
            released: carried.released(),
            binding: None,
            rings: None,
        },
        opening,
    ))
}
