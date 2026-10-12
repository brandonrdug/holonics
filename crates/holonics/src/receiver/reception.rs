//! **Joint reception: an interaction that changes both participants and returns the receipt.**
//!
//! [definition] To receive is to measure and compare
//! ([§10](../../../../docs/ELEMENTARY_OBJECTS.md#10-receipt)): reception is an interaction
//! `I_C(|H_S⟩, |H_R⟩) = (|H'_S⟩, |H'_R⟩, f_R)` that changes both participants. A source and a
//! receiver are joined in one Holon law ([`JointLaw`]): a [`ReferenceHolon`] whose storage splits
//! as source ⊕ receiver with no cross block, so the stored energy is the two participants' own
//! (`Holarchy/Reception.JointLaw.Q`). The joint law of two Holons joined at ports is a
//! Holarchy's whole ([`JointLaw::of_holarchy`]). One admitted joint step **is solved** from the
//! law, never taken as an input: the Dirac-form implicit-midpoint step of
//! [`ReferenceHolon::commit_balance`], refused with `NotUniquelySolvable` or `Inconsistent` exactly when
//! the step does not determine the motion (Lean `Holarchy/Reception.interact`, `interact_ok_iff`:
//! a singular step matrix `1 − (h/2)(J − R)Q` is refused).
//!
//! [`JointLaw::interact`] returns an [`InteractionReturn`] whose forward is the solved
//! [`JointStep`]: both participants' next states, the receiver's face and its motion, the port bond
//! at the external ports (the supply and the pulled-back midpoint effort, Lean
//! `InteractionReturn.boundaryBond`), the stored energy of each participant before and after, the
//! certified balance and the unresolved fibre; and whose receipt is the receipt law's.
//! [`InteractionReturn`] is generic in its forward, pullback and deposit payloads, each a
//! [`Component`] present or declared absent (rebuild step 4 addition 6), so that every consumer
//! (the joint law here, the HNN's execution port) returns the one owner's type. The face is `ρ(t, x_S, x_R) = C_S x_S + C_R x_R + o + t·c` ([`ReceiverFace`]); over the
//! solved step its change splits exactly into the source's motion, the receiver's own motion and
//! the chart's explicit motion, `Δy = C_S Δx_S + C_R Δx_R + h c`, the discrete moving-receiver
//! rate on the law's own field ([`FaceMotion`]).
//!
//! [definition] **`HolonLaw::receive` is the zero-storage specialization**
//! ([`JointLaw::reading`], `Holarchy/Reception.zero_storage_receiver_is_passive_reading`). A
//! receiver that stores nothing, coupled at the source's storage efforts by `C` (`ẋ_R = C ē_S`,
//! and `Cᵀ ē_R` back into the source), has zero effort, so it exerts no back-action: the source
//! advances by its own law, the receiver changes by `h C ē_S`, the bond it presents to the source
//! is a passive-coholon bond of zero power, and the joint balance is the source's own.
//!
//! | Lean `Holarchy/Reception` | Rust |
//! |---|---|
//! | `JointLaw`, `JointLaw.Q`, `stepMatrix`, `stepSource`, `jointStep_iff`, `solveStep_unique` | [`JointLaw`], [`JointLaw::interact`] |
//! | `interact`, `interact_ok_iff`, `interact_solves`, `StepRefusal.singular`, `singular_step_refused` | [`JointLaw::interact`] |
//! | `InteractionReturn`, `readStep`, `boundaryBond_power` | [`InteractionReturn`], [`JointStep::boundary`] |
//! | `InteractionReturn.balance`, `readStep_stored_split` | [`JointStep::balance`], [`JointStep::stored_before`] |
//! | `readStep_passive`, `active_element_is_not_passive` | tests |
//! | `readStep_unresolved_face`, `unresolved_fibre_is_plural` | [`UnresolvedFibre`] |
//! | `JointLaw.field`, `moving_receiver_rate_of_law` | [`FaceMotion`] |
//! | `zero_storage_receiver_is_passive_reading` | [`JointLaw::reading`], [`crate::holon::law::HolonLaw::receive`] |
//! | `reception_changes_both` | test |
//!
//! [open] The Rust law goes beyond Lean's `JointLaw` `ẋ = (J − R)Qx + Bu`: it is any Dirac
//! structure in kernel form with active relation and pump schedule, whose balance carries the
//! active power, the deposition work and the discretization defect, and its external ports take
//! the supply as effort, so the port bond is `(Bᵀē, u)` with the roles of Lean's `(u, Bᵀē)`
//! exchanged (the same power). A refusal names the nullity or the inconsistency where Lean's
//! `StepRefusal.singular` carries a kernel vector. [`FaceMotion`] is the exact discrete instance of
//! `moving_receiver_rate_of_law` for an affine face over the solved midpoint step
//! (`Δy = C_S Δx_S + C_R Δx_R + h c`). The Dirac-form joint step and the discrete face law are owed
//! in #62.

use num_traits::{One, Zero};

use crate::aeon::Reading;

use crate::holarchy::Holarchy;
use crate::holon::dirac::DiracStructure;
use crate::holon::element::{Pump, PumpSchedule};
use crate::holon::law::{EnergyBalance, HolonLaw, ReferenceHolon, Scheme};
use crate::holon::port::Bond;
use crate::holon::{Holon, HolonError, HolonState, PortCounts, PortHolon};
use crate::ratio::Rat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::SymmetricForm;
use crate::ratio::linear::vector::{
    add, at, form_matrix, matrix, matrix_form, scale, sub, submatrix,
};
use crate::receiver::receipt::{Receipt, ReceiptLaw};

pub mod comparison;
pub mod continuation;

/// [agent-inferred, October 11] A joint law reads each participant's energy from its storage block,
/// so a descriptor mass (`Holon::with_mass`, whose energy form is `QᵀM`) is refused here until the
/// joint law carries it.
fn refuse_mass(holon: &Holon) -> Result<(), HolonError> {
    if holon.mass().is_some() {
        return Err(HolonError::Unsupported {
            what: "a joint law of a descriptor Holon",
            reason: "the joint law reads each participant's energy from its storage block, not QᵀM",
        });
    }
    Ok(())
}

/// [definition] **The joint law of a source and a receiver**: a Holon law whose storage splits as
/// the first `source` coordinates and the rest, with no cross block at any commit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointLaw {
    law: ReferenceHolon,
    source: usize,
}

impl JointLaw {
    /// Refuses a split beyond the storage, or a storage form (declared or scheduled) that couples
    /// the source and the receiver.
    pub fn new(law: ReferenceHolon, source: usize) -> Result<Self, HolonError> {
        let holon = law.holon();
        refuse_mass(holon)?;
        let sigma = holon.port_holon().counts().storage;
        if source > sigma {
            return Err(HolonError::Shape {
                what: "source storage extent",
                expected: sigma,
                found: source,
            });
        }
        let period = holon.pump().map_or(1, |pump| pump.schedule.period()) as u64;
        for commit in 0..period {
            let form = holon.storage_at(commit);
            for i in 0..source {
                for j in source..sigma {
                    if !form.at(i, j).is_zero() {
                        return Err(HolonError::Unsupported {
                            what: "a joint law",
                            reason: "its storage couples the source and the receiver",
                        });
                    }
                }
            }
        }
        Ok(Self { law, source })
    }

    /// **The pair joined in a Holarchy**: the whole's law at a declared step and scheme, the left
    /// constituent the source and the right the receiver (the whole's storage is their block).
    pub fn of_holarchy(holarchy: &Holarchy, step: Rat, scheme: Scheme) -> Result<Self, HolonError> {
        Self::new(
            ReferenceHolon::new(holarchy.whole().clone(), step, scheme)?,
            holarchy.left().port_holon().counts().storage,
        )
    }

    /// [definition] **The zero-storage reading receiver** of a source law
    /// (`Holarchy/Reception.zero_storage_receiver_is_passive_reading`): `reader.rows()` receiver
    /// coordinates with zero storage, coupled at the source's storage efforts by the skew pair
    /// `ẋ_R = C ē_S`, `ẋ_S += −Cᵀ ē_R`. The joint structure is the source's Dirac structure with
    /// the source storage flow read as `f_S − Cᵀ e_R`, plus the rows `f_R + C e_S = 0`; it is
    /// re-certified Dirac. Named ports, the complex and the navigators stay with the source.
    ///
    /// [definition; agent-inferred, October 11; G14] **Scope: a zero-storage specialization, not a
    /// cellular receiver join.** The joint law is a port Holon of the pair (one Dirac structure, the
    /// source's storage and resistance widened by zero receiver storage, its active relation and
    /// pump): the receiver has no complex, connection, interior chain, port faces, named ports,
    /// navigators or restrictions, and no [`Gluing`](crate::holarchy::Gluing) joins it to the
    /// source, so [`JointLaw::law`]'s Holon is not a [`Holarchy`] whole and carries none of the
    /// join's retained constituents. A consumer that admits it as a full Holon of the receiver's
    /// join states this scope at admission; the join of a source and a cellular receiver at ports is
    /// [`JointLaw::of_holarchy`].
    pub fn reading(source: &ReferenceHolon, reader: &ExactRatMatrix) -> Result<Self, HolonError> {
        let holon = source.holon();
        refuse_mass(holon)?;
        let port_holon = holon.port_holon();
        let c = port_holon.counts();
        if reader.columns() != c.storage {
            return Err(HolonError::Shape {
                what: "reader columns (source storage)",
                expected: c.storage,
                found: reader.columns(),
            });
        }
        let (sigma, receivers, n) = (c.storage, reader.rows(), c.total());
        let form = port_holon.dirac().form();
        let (f, e) = (form.flow_matrix()?, form.effort_matrix()?);
        let (rows, ports) = (f.rows() + receivers, n + receivers);
        // Joint port j: source storage (j < σ), receiver storage (σ ≤ j < σ + r), then the rest.
        let old = |j: usize| -> Option<usize> {
            if j < sigma {
                Some(j)
            } else if j < sigma + receivers {
                None
            } else {
                Some(j - receivers)
            }
        };
        let flow = matrix(rows, ports, |row, j| {
            if row < f.rows() {
                old(j).map_or(Rat::zero(), |p| at(&f, row, p))
            } else if j == sigma + (row - f.rows()) {
                Rat::one()
            } else {
                Rat::zero()
            }
        })?;
        let effort = matrix(rows, ports, |row, j| {
            if row < f.rows() {
                match old(j) {
                    Some(p) => at(&e, row, p),
                    // −(F_S Cᵀ)_(row, j−σ): the source flow read as f_S − Cᵀ e_R.
                    None => (0..sigma).fold(Rat::zero(), |sum, i| {
                        sum - at(&f, row, i) * at(reader, j - sigma, i)
                    }),
                }
            } else if j < sigma {
                at(reader, row - f.rows(), j)
            } else {
                Rat::zero()
            }
        })?;
        let widen = |form: &SymmetricForm| form.direct_sum(&SymmetricForm::zeros(receivers));
        let joint = PortHolon::new(
            DiracStructure::kernel_form(&flow, &effort)?,
            PortCounts {
                storage: sigma + receivers,
                ..c
            },
            widen(port_holon.storage()),
            port_holon.resistance().clone(),
        )?;
        let mut joint = Holon::new(joint)?.with_active(holon.active().clone())?;
        if let Some(pump) = holon.pump() {
            let forms = (0..pump.schedule.period() as u64)
                .map(|commit| widen(pump.schedule.storage_at(commit)))
                .collect();
            joint = joint.with_pump(Pump {
                schedule: PumpSchedule::new(forms)?,
                clock: pump.clock.clone(),
            })?;
        }
        Self::new(
            ReferenceHolon::new(joint, source.step().clone(), source.scheme())?,
            sigma,
        )
    }

    pub fn law(&self) -> &ReferenceHolon {
        &self.law
    }

    pub fn source_extent(&self) -> usize {
        self.source
    }

    pub fn receiver_extent(&self) -> usize {
        self.law.holon().port_holon().counts().storage - self.source
    }

    /// Each participant's own stored energy under the storage in force at a commit.
    fn stored(&self, configuration: &[Rat], commit: u64) -> Result<StoredEnergy, HolonError> {
        let q = form_matrix(self.law.holon().storage_at(commit));
        let sigma = configuration.len();
        let source: Vec<usize> = (0..self.source).collect();
        let receiver: Vec<usize> = (self.source..sigma).collect();
        let energy = |indices: &[usize]| -> Result<Rat, HolonError> {
            let block = matrix_form(&submatrix(&q, indices, indices)?)?;
            let x: Vec<Rat> = indices.iter().map(|i| configuration[*i].clone()).collect();
            crate::holon::element::storage_energy(&block, &x)
        };
        Ok(StoredEnergy {
            source: energy(&source)?,
            receiver: energy(&receiver)?,
        })
    }

    /// [proved-derived; implemented-exact] **Joint reception** (Lean `Holarchy/Reception.interact`,
    /// `interact_solves`): solve one step of the joint law from `state` (source ⊕ receiver) under
    /// the external efforts `input`, refuse a step that does not determine the motion
    /// (`interact_ok_iff`) or whose balance does not close, and return what the interaction
    /// returns.
    pub fn interact(
        &self,
        state: &HolonState,
        input: &[Rat],
        face: &ReceiverFace,
        receipt: &ReceiptLaw,
    ) -> Result<InteractionReturn<JointStep>, HolonError> {
        let (sigma_s, sigma_r) = (self.source, self.receiver_extent());
        if face.source.columns() != sigma_s || face.receiver.columns() != sigma_r {
            return Err(HolonError::Shape {
                what: "receiver face columns (source ⊕ receiver)",
                expected: sigma_s + sigma_r,
                found: face.source.columns() + face.receiver.columns(),
            });
        }
        // [G14] The joint step continues only a word the scheme-specific checker has read: the
        // reference law's candidate is checked against its declared scheme, step and input
        // (`holon::conformance::check_declared_advance`, the free entry no implementation can
        // stand in for) before any of it is published.
        let checked = crate::holon::conformance::check_declared_advance(&self.law, state, input)?;
        let advance = &checked.advance;
        if !advance.balance.is_exact() {
            return Err(HolonError::ConformanceFailed {
                what: "the joint balance closes",
            });
        }
        let before = &state.configuration;
        let after = &advance.state.configuration;
        let (source_before, receiver_before) = before.split_at(sigma_s);
        let (source_after, receiver_after) = after.split_at(sigma_s);
        let motion = FaceMotion {
            source: face.source.apply(&sub(source_after, source_before))?,
            receiver: face.receiver.apply(&sub(receiver_after, receiver_before))?,
            chart: scale(self.law.step(), &face.chart_rate),
        };
        let face_after = add(
            &face.read(source_before, receiver_before)?,
            &add(&add(&motion.source, &motion.receiver), &motion.chart),
        );
        let directions = face.receiver.kernel_basis()?;
        let returned = InteractionReturn {
            forward: Component::Present(JointStep {
                next_source: source_after.to_vec(),
                next_receiver: receiver_after.to_vec(),
                commit: advance.state.commit,
                face: face_after,
                face_motion: motion,
                boundary: self.law.kinds(advance)?.external,
                stored_before: self.stored(before, state.commit)?,
                stored_after: self.stored(after, advance.state.commit)?,
                balance: advance.balance.clone(),
                unresolved: UnresolvedFibre {
                    point: receiver_after.to_vec(),
                    directions,
                },
            }),
            pullback: Component::Absent("a joint step returns no covector"),
            deposit: Component::Absent(
                "a joint step stages no material; its deposition work is in its balance",
            ),
            order: Component::Absent("a joint step reads no source order"),
            phases: Component::Absent("a joint step is bound to no receiving phases"),
            receipt: receipt.receive(after)?,
        };
        // [G14] The return is validated against this operation's requirement before it leaves.
        Ok(returned.validated(&Requirement::joint_step())?)
    }
}

/// [definition] **A moving receiver's face** `ρ(t, x_S, x_R) = C_S x_S + C_R x_R + o + t·c`: it
/// reads the source, its own state and its chart's explicit motion `c = ∂_t ρ`, read from the
/// step's start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiverFace {
    source: ExactRatMatrix,
    receiver: ExactRatMatrix,
    offset: Vec<Rat>,
    chart_rate: Vec<Rat>,
}

impl ReceiverFace {
    pub fn new(
        source: ExactRatMatrix,
        receiver: ExactRatMatrix,
        offset: Vec<Rat>,
        chart_rate: Vec<Rat>,
    ) -> Result<Self, HolonError> {
        let rows = source.rows();
        for (found, what) in [
            (receiver.rows(), "receiver face rows"),
            (offset.len(), "face offset"),
            (chart_rate.len(), "face chart rate"),
        ] {
            if found != rows {
                return Err(HolonError::Shape {
                    what,
                    expected: rows,
                    found,
                });
            }
        }
        Ok(Self {
            source,
            receiver,
            offset,
            chart_rate,
        })
    }

    /// The face that reads the receiver's own state and nothing else.
    pub fn receiver_state(source: usize, receiver: usize) -> Result<Self, HolonError> {
        Self::new(
            ExactRatMatrix::zero(receiver, source)?,
            ExactRatMatrix::identity(receiver)?,
            vec![Rat::zero(); receiver],
            vec![Rat::zero(); receiver],
        )
    }

    /// The face at the step's start.
    pub fn read(&self, source: &[Rat], receiver: &[Rat]) -> Result<Vec<Rat>, HolonError> {
        Ok(add(
            &add(&self.source.apply(source)?, &self.receiver.apply(receiver)?),
            &self.offset,
        ))
    }

    /// The declared explicit motion of this chart, for a consumer's clock admission.
    /// Reading this does not advance either participant or choose a receiving face.
    pub fn chart_rate(&self) -> &[Rat] {
        &self.chart_rate
    }
}

/// [definition] **The face's motion over the solved step**, split into the three terms of the
/// moving-receiver rate: `C_S Δx_S` (the source's motion), `C_R Δx_R` (the receiver's own motion)
/// and `h c` (the chart's explicit motion). Their sum is the face's change, exactly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FaceMotion {
    pub source: Vec<Rat>,
    pub receiver: Vec<Rat>,
    pub chart: Vec<Rat>,
}

/// [definition] Each participant's own stored energy; the joint storage is their sum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredEnergy {
    pub source: Rat,
    pub receiver: Rat,
}

impl StoredEnergy {
    pub fn joint(&self) -> Rat {
        &self.source + &self.receiver
    }
}

/// [definition] **The unresolved fibre**: the receiver states the face does not separate from the
/// reached one, `x_R⁺ + ker C_R` (Lean `Holarchy/Reception.readStep_unresolved_face`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnresolvedFibre {
    pub point: Vec<Rat>,
    pub directions: Vec<Vec<Rat>>,
}

/// [definition] **A component of an interaction's return**: present, or a declared absence with
/// its reason, never a default value (rebuild step 4 addition 6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Component<T> {
    Absent(&'static str),
    Present(T),
}

impl<T> Component<T> {
    /// The present value, if any.
    pub fn present(&self) -> Option<&T> {
        match self {
            Component::Present(value) => Some(value),
            Component::Absent(_) => None,
        }
    }

    /// The present value by value, if any.
    pub fn into_present(self) -> Option<T> {
        match self {
            Component::Present(value) => Some(value),
            Component::Absent(_) => None,
        }
    }

    /// Whether the component is present.
    pub fn is_present(&self) -> bool {
        matches!(self, Component::Present(_))
    }

    /// The declared reason of an absence.
    pub fn reason(&self) -> Option<&'static str> {
        match self {
            Component::Absent(reason) => Some(reason),
            Component::Present(_) => None,
        }
    }
}

/// [definition] **The source order of a return**: each region's clock read in turns of its
/// period, as an aeon reading (windings and open phase), and the cells counted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceOrder {
    pub rings: Vec<Reading>,
    pub cells: u64,
}

/// [definition] **The solved joint step of a reception** `(|H'_S⟩, |H'_R⟩, f_R)`: both participants'
/// next states, the joint commit, the receiver's face and its motion, the port bond at the external
/// ports (Lean `InteractionReturn.boundaryBond`), each participant's stored energy before and after,
/// the certified balance and the unresolved fibre. Only [`JointLaw::interact`] builds one, and only
/// when the balance closes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointStep {
    next_source: Vec<Rat>,
    next_receiver: Vec<Rat>,
    commit: u64,
    face: Vec<Rat>,
    face_motion: FaceMotion,
    boundary: Bond,
    stored_before: StoredEnergy,
    stored_after: StoredEnergy,
    balance: EnergyBalance,
    unresolved: UnresolvedFibre,
}

impl JointStep {
    /// The reached joint point, in the producing law's source ⊕ receiver storage order.
    ///
    /// `JointLaw::interact` already checked and solved this point. Preserve both returned
    /// blocks and that solve's commit; reading it again does not execute another step. No
    /// caller-supplied configuration, split or commit is accepted at this boundary.
    pub fn next_state(&self) -> HolonState {
        let mut configuration = self.next_source.clone();
        configuration.extend_from_slice(&self.next_receiver);
        HolonState::at(configuration, self.commit)
    }

    pub fn next_source(&self) -> &[Rat] {
        &self.next_source
    }

    pub fn next_receiver(&self) -> &[Rat] {
        &self.next_receiver
    }

    /// The joint commit reached.
    pub fn commit(&self) -> u64 {
        self.commit
    }

    /// The receiver's face at the reached state.
    pub fn face(&self) -> &[Rat] {
        &self.face
    }

    pub fn face_motion(&self) -> &FaceMotion {
        &self.face_motion
    }

    /// The port bond at the external ports: flow `Bᵀ ē` against the declared effort `u`, whose
    /// power times the step is the supplied energy (Lean `boundaryBond_power`).
    pub fn boundary(&self) -> &Bond {
        &self.boundary
    }

    pub fn stored_before(&self) -> &StoredEnergy {
        &self.stored_before
    }

    pub fn stored_after(&self) -> &StoredEnergy {
        &self.stored_after
    }

    /// The certified balance: `stored_change = −dissipated + port + active + deposition_work +
    /// discretization_defect`, residual zero.
    pub fn balance(&self) -> &EnergyBalance {
        &self.balance
    }

    pub fn unresolved(&self) -> &UnresolvedFibre {
        &self.unresolved
    }
}

/// [definition] **What an interaction returns** (Lean `Holarchy/Reception.InteractionReturn`;
/// rebuild step 4 addition 6), generic in its owner over its payloads so that this module never
/// depends on a consumer: the **forward** (what the passage produced), the **pullback** (the
/// covectors it returns), the **deposit** (the material it stages or applies), each a
/// [`Component`], present or a declared absence; the **source order**; the **receiving phases** it
/// was bound to (`Ph`); and the **receipt** (`Rc`): per-region readings in their own clocks, with
/// whatever balance, fibres and work the owner's receipt carries.
///
/// The joint law's return is `InteractionReturn<JointStep>`: its forward is the solved step, its
/// pullback and deposit are declared absences, it has no source order or receiving phases, and its
/// receipt is the [`Receipt`] of its [`ReceiptLaw`]. The HNN's execution port fills every
/// component (`crate::hnn::port`), returning faces, ratios, readings and handles, never its
/// resident's state.
///
/// [definition; agent-inferred, October 11; G14] **The parts are authorable, so each operation
/// states which it owes.** The fields are public and [`Component::Absent`] is any text: nothing in
/// the type says an operation that must return its forward did. The owner of an operation states a
/// [`Requirement`] (which parts must be present; every other part may be absent only with a
/// declared reason) and its producer validates the return against it before returning
/// ([`InteractionReturn::validated`]): a required part that is absent, or an absence with no reason,
/// is a typed [`ReturnRefusal`]. The joint law's passive return (pullback, deposit, order and phases
/// declared absent) is [`Requirement::joint_step`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InteractionReturn<Fw = (), Pb = (), Dp = (), Ph = (), Rc = Receipt> {
    pub forward: Component<Fw>,
    pub pullback: Component<Pb>,
    pub deposit: Component<Dp>,
    pub order: Component<SourceOrder>,
    pub phases: Component<Ph>,
    pub receipt: Rc,
}

impl<Pb, Dp, Ph, Rc> InteractionReturn<JointStep, Pb, Dp, Ph, Rc> {
    /// The solved joint step, when the forward is present.
    pub fn step(&self) -> Option<&JointStep> {
        self.forward.present()
    }
}

/// [definition; agent-inferred, October 11; G14] **The parts of an interaction's return** that an
/// operation may owe: the forward, the pullback, the deposit, the source order and the receiving
/// phases. The receipt is the owner's own and carries no requirement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReturnPart {
    Forward,
    Pullback,
    Deposit,
    Order,
    Phases,
}

impl ReturnPart {
    /// Every part, in the order [`InteractionReturn::validate`] reads them.
    pub const ALL: [ReturnPart; 5] = [
        ReturnPart::Forward,
        ReturnPart::Pullback,
        ReturnPart::Deposit,
        ReturnPart::Order,
        ReturnPart::Phases,
    ];
}

/// [definition; agent-inferred, October 11; G14] **What an operation owes in its return**: which
/// parts must be [`Component::Present`]. Every other part may be absent, and only with a declared
/// reason (a non-empty text). It is built from the named constructors, never from a field:
///
/// - [`Requirement::none`]: every part may be absent (each with its reason);
/// - [`Requirement::forward_only`]: the forward is owed, the rest may be declared absent;
/// - [`Requirement::all`]: every part is owed;
/// - [`Requirement::and`] adds one more owed part to any requirement, so an operation that owes
///   the forward, the phases and the order is
///   `Requirement::forward_only().and(ReturnPart::Phases).and(ReturnPart::Order)`;
/// - [`Requirement::joint_step`]: the passive joint step (`JointLaw::interact`, the bound
///   `JointProducer::interact`): the forward, with the pullback, deposit, order and phases declared
///   absent;
/// - [`Requirement::storage_return`]: a storage-only return (`JointProducer::return_storage`): the
///   forward and the deposit.
///
/// The HNN's operations state their own from these (the forward and phases of an ingest, the forward
/// and deposit of a deposit, and so on) where they produce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Requirement {
    forward: bool,
    pullback: bool,
    deposit: bool,
    order: bool,
    phases: bool,
}

impl Requirement {
    /// No part is owed: every one may be absent, each with a declared reason.
    pub const fn none() -> Self {
        Self {
            forward: false,
            pullback: false,
            deposit: false,
            order: false,
            phases: false,
        }
    }

    /// The forward is owed; the rest may be declared absent.
    pub const fn forward_only() -> Self {
        Self::none().and(ReturnPart::Forward)
    }

    /// Every part is owed.
    pub const fn all() -> Self {
        Self::none()
            .and(ReturnPart::Forward)
            .and(ReturnPart::Pullback)
            .and(ReturnPart::Deposit)
            .and(ReturnPart::Order)
            .and(ReturnPart::Phases)
    }

    /// This requirement, and `part` owed as well.
    pub const fn and(self, part: ReturnPart) -> Self {
        match part {
            ReturnPart::Forward => Self {
                forward: true,
                ..self
            },
            ReturnPart::Pullback => Self {
                pullback: true,
                ..self
            },
            ReturnPart::Deposit => Self {
                deposit: true,
                ..self
            },
            ReturnPart::Order => Self {
                order: true,
                ..self
            },
            ReturnPart::Phases => Self {
                phases: true,
                ..self
            },
        }
    }

    /// Whether `part` is owed.
    pub const fn requires(&self, part: ReturnPart) -> bool {
        match part {
            ReturnPart::Forward => self.forward,
            ReturnPart::Pullback => self.pullback,
            ReturnPart::Deposit => self.deposit,
            ReturnPart::Order => self.order,
            ReturnPart::Phases => self.phases,
        }
    }

    /// The passive joint step: the forward is owed; the covector, the material, the source order
    /// and the receiving phases are declared absent.
    pub const fn joint_step() -> Self {
        Self::forward_only()
    }

    /// A storage-only return: the forward and the deposit are owed.
    pub const fn storage_return() -> Self {
        Self::forward_only().and(ReturnPart::Deposit)
    }
}

/// Why a return was refused against its operation's [`Requirement`].
#[derive(Clone, Copy, Debug, thiserror::Error, PartialEq, Eq)]
pub enum ReturnRefusal {
    /// The operation owes this part and it is absent (the reason the producer declared, possibly
    /// empty).
    #[error("the operation owes its {part:?} and it is absent ({reason:?})")]
    RequiredAbsent {
        part: ReturnPart,
        reason: &'static str,
    },
    /// A part the operation does not owe is absent with no declared reason.
    #[error("the {part:?} is absent with no declared reason")]
    UndeclaredAbsence { part: ReturnPart },
}

impl<Fw, Pb, Dp, Ph, Rc> InteractionReturn<Fw, Pb, Dp, Ph, Rc> {
    /// Read the return against the operation's requirement: every part is read in
    /// [`ReturnPart::ALL`] order; an owed part that is absent is [`ReturnRefusal::RequiredAbsent`],
    /// and any other absent part must carry a non-empty declared reason
    /// ([`ReturnRefusal::UndeclaredAbsence`]). Present parts are not inspected: what a payload
    /// means is its owner's.
    pub fn validate(&self, requirement: &Requirement) -> Result<(), ReturnRefusal> {
        let parts = [
            (
                ReturnPart::Forward,
                self.forward.reason(),
                self.forward.is_present(),
            ),
            (
                ReturnPart::Pullback,
                self.pullback.reason(),
                self.pullback.is_present(),
            ),
            (
                ReturnPart::Deposit,
                self.deposit.reason(),
                self.deposit.is_present(),
            ),
            (
                ReturnPart::Order,
                self.order.reason(),
                self.order.is_present(),
            ),
            (
                ReturnPart::Phases,
                self.phases.reason(),
                self.phases.is_present(),
            ),
        ];
        for (part, reason, present) in parts {
            if present {
                continue;
            }
            let reason = reason.unwrap_or("");
            if requirement.requires(part) {
                return Err(ReturnRefusal::RequiredAbsent { part, reason });
            }
            if reason.is_empty() {
                return Err(ReturnRefusal::UndeclaredAbsence { part });
            }
        }
        Ok(())
    }

    /// The return itself, once it has passed [`InteractionReturn::validate`]: what a producer
    /// returns.
    pub fn validated(self, requirement: &Requirement) -> Result<Self, ReturnRefusal> {
        self.validate(requirement)?;
        Ok(self)
    }

    /// [definition; agent-inferred, October 11; G14, the enforcement record §7] **The return issued
    /// for its operation** ([`ValidatedReturn`]): validated against `Op`'s fixed requirement, then
    /// sealed. The only constructor of a [`ValidatedReturn`].
    pub fn issued<Op: Operation>(self) -> Result<ValidatedReturn<Op, Self>, ReturnRefusal> {
        self.validate(&Op::REQUIREMENT)?;
        Ok(ValidatedReturn {
            inner: self,
            operation: std::marker::PhantomData,
        })
    }
}

/// [definition; agent-inferred, October 11; G14, the enforcement record §7] **An operation whose
/// return is issued against a fixed requirement.** The operation is a type, so a consumer that names it
/// receives only returns validated against its requirement, and no producer can choose a weaker one.
pub trait Operation {
    /// What the operation owes.
    const REQUIREMENT: Requirement;
}

/// [definition; agent-inferred, October 11; G14, the enforcement record §7] **A return validated
/// against its operation's requirement**, issued only by [`InteractionReturn::issued`]: its owed parts
/// are present by construction, its fields are private, and it is read through `Deref`, so a
/// forwarding producer can neither omit an owed part nor weaken the requirement (Codex's 02fa2fa2).
/// [`ValidatedReturn::into_return`] gives the parts back as a plain return, which must be issued again
/// to be returned as this type.
///
/// ```compile_fail,E0451
/// use holonics::receiver::reception::{InteractionReturn, Operation, ValidatedReturn};
/// fn forged<Op: Operation>(inner: InteractionReturn) -> ValidatedReturn<Op, InteractionReturn> {
///     ValidatedReturn { inner, operation: std::marker::PhantomData }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedReturn<Op, R> {
    inner: R,
    operation: std::marker::PhantomData<fn() -> Op>,
}

impl<Op, R> std::ops::Deref for ValidatedReturn<Op, R> {
    type Target = R;

    fn deref(&self) -> &R {
        &self.inner
    }
}

impl<Op, R> ValidatedReturn<Op, R> {
    /// The parts, as a plain return.
    pub fn into_return(self) -> R {
        self.inner
    }
}

#[cfg(test)]
mod tests {
    use num_traits::Signed;

    use super::*;
    use crate::holarchy::Gluing;
    use crate::holon::element::ActiveRelation;
    use crate::ratio::linear::vector::{integer_matrix, ints};
    use crate::ratio::{integer, rat};
    use crate::receiver::receipt::RegionChart;

    fn zero(rows: usize, columns: usize) -> ExactRatMatrix {
        ExactRatMatrix::zero(rows, columns).unwrap()
    }

    fn joint(
        coupling: &[&[i64]],
        resistance: &ExactRatMatrix,
        input: &ExactRatMatrix,
        active: Option<ExactRatMatrix>,
    ) -> JointLaw {
        let omega = integer_matrix(coupling).unwrap();
        let n = omega.rows();
        let port_holon = PortHolon::medium(
            &omega,
            resistance,
            SymmetricForm::from_diagonal(vec![integer(1); n]),
            input,
            active.is_some(),
        )
        .unwrap();
        let mut holon = Holon::new(port_holon).unwrap();
        if let Some(active) = active {
            holon = holon
                .with_active(ActiveRelation::new(active).unwrap())
                .unwrap();
        }
        JointLaw::new(
            ReferenceHolon::new(holon, integer(1), Scheme::Midpoint).unwrap(),
            1,
        )
        .unwrap()
    }

    fn no_receipt(extent: usize) -> ReceiptLaw {
        ReceiptLaw::new(extent, Vec::new(), Vec::new()).unwrap()
    }

    /// `Holarchy/Reception.InteractionReturn.balance`, `readStep_stored_split`, `boundaryBond_power`:
    /// two media joined
    /// at a shared port form a Holarchy whose whole is the joint law; its solved step's balance
    /// closes and the stored energy is the two participants' own before and after.
    #[test]
    fn joint_reception_balances_and_splits_the_stored_energy() {
        let medium = |g: i64| {
            Holon::new(
                PortHolon::medium(
                    &zero(1, 1),
                    &integer_matrix(&[&[1]]).unwrap(),
                    SymmetricForm::from_diagonal(vec![integer(g)]),
                    &integer_matrix(&[&[1, 1]]).unwrap(),
                    false,
                )
                .unwrap(),
            )
            .unwrap()
        };
        let holarchy = medium(2)
            .interconnect(&medium(3), &Gluing::at_ports(vec![(1, 0)]).unwrap())
            .unwrap();
        let law = JointLaw::of_holarchy(&holarchy, rat(1, 2), Scheme::Midpoint).unwrap();
        let state = HolonState::new(ints(&[3, -1]));
        let returned = law
            .interact(
                &state,
                &ints(&[2, -1]),
                &ReceiverFace::receiver_state(1, 1).unwrap(),
                &no_receipt(2),
            )
            .unwrap()
            .forward
            .into_present()
            .unwrap();
        let energy = |x: &[Rat], commit| {
            crate::holon::element::storage_energy(law.law().holon().storage_at(commit), x).unwrap()
        };
        let after = returned.next_state();
        assert_eq!(
            returned.stored_before().joint(),
            energy(&state.configuration, 0)
        );
        assert_eq!(after.commit, returned.commit());
        assert_eq!(
            returned.stored_after().joint(),
            energy(&after.configuration, after.commit)
        );
        assert_eq!(
            returned.stored_after().joint() - returned.stored_before().joint(),
            returned.balance().stored_change
        );
        assert!(returned.balance().is_exact());
        assert_eq!(
            returned.balance().port,
            law.law().step() * returned.boundary().power()
        );
    }

    /// The producer validates the originating layout; continuation uses its returned commit,
    /// rather than committing the already reached point a second time.
    #[test]
    fn continuation_keeps_both_blocks_and_the_producing_commit() {
        let law = joint(&[&[0, -1], &[1, 0]], &zero(2, 2), &zero(2, 0), None);
        let face = ReceiverFace::receiver_state(1, 1).unwrap();
        let receipt = no_receipt(2);
        let mut state = HolonState::at(ints(&[1, 0]), 1);
        for expected_commit in [2, 3] {
            let returned = law.interact(&state, &[], &face, &receipt).unwrap();
            let step = returned.step().unwrap();
            let mut old_configuration = step.next_source().to_vec();
            old_configuration.extend_from_slice(step.next_receiver());
            let next = step.next_state();
            assert_eq!(next, HolonState::at(old_configuration, expected_commit));
            assert_eq!(&next.configuration[..1], step.next_source());
            assert_eq!(&next.configuration[1..], step.next_receiver());
            assert_eq!(step.next_state(), next);
            state = next;
        }
        assert_eq!(
            law.interact(&HolonState::at(ints(&[1]), 1), &[], &face, &receipt),
            Err(HolonError::Shape {
                what: "state configuration",
                expected: 2,
                found: 1,
            })
        );
    }

    /// `Holarchy/Reception.readStep_passive`: with a certified resistance, a passive active
    /// relation and no pump, the solved step's stored energy grows by no more than the supply.
    #[test]
    fn a_passive_joint_step_stores_no_more_than_it_is_supplied() {
        let law = joint(
            &[&[0, -1], &[1, 0]],
            &integer_matrix(&[&[1, 0], &[0, 2]]).unwrap(),
            &integer_matrix(&[&[1], &[0]]).unwrap(),
            None,
        );
        let returned = law
            .interact(
                &HolonState::new(ints(&[1, 2])),
                &ints(&[3]),
                &ReceiverFace::receiver_state(1, 1).unwrap(),
                &no_receipt(2),
            )
            .unwrap()
            .forward
            .into_present()
            .unwrap();
        let grown = returned.stored_after().joint() - returned.stored_before().joint();
        assert!(returned.balance().dissipated.is_positive());
        assert!(grown <= returned.balance().port);
    }

    /// `Holarchy/Reception.active_element_is_not_passive`: an active relation `L = 1` triples the
    /// state from `(1, 0)` with nothing supplied; the stored energy grows `1/2 → 9/2` beyond the
    /// zero supply, and the balance still closes with active power `4`.
    #[test]
    fn an_active_element_is_not_passive() {
        let law = joint(
            &[&[0, 0], &[0, 0]],
            &zero(2, 2),
            &zero(2, 0),
            Some(ExactRatMatrix::identity(2).unwrap()),
        );
        let returned = law
            .interact(
                &HolonState::new(ints(&[1, 0])),
                &[],
                &ReceiverFace::receiver_state(1, 1).unwrap(),
                &no_receipt(2),
            )
            .unwrap()
            .forward
            .into_present()
            .unwrap();
        assert_eq!(returned.next_source(), &ints(&[3]));
        assert_eq!(returned.stored_before().joint(), rat(1, 2));
        assert_eq!(returned.stored_after().joint(), rat(9, 2));
        assert_eq!(returned.balance().active, integer(4));
        assert!(returned.balance().port.is_zero());
        assert!(returned.stored_after().joint() - returned.stored_before().joint() > Rat::zero());
    }

    /// `Holarchy/Reception.reception_changes_both`: a source at `1` and a receiver at `0` joined by
    /// a gyrator move to `3/5` and `4/5`; the receiver gains exactly the `8/25` the source loses,
    /// with nothing supplied or dissipated. The receipt reads the reached joint state.
    #[test]
    fn reception_changes_both_participants() {
        let law = joint(&[&[0, -1], &[1, 0]], &zero(2, 2), &zero(2, 0), None);
        let receipt = ReceiptLaw::new(2, vec![ints(&[0, 5])], vec![RegionChart::rate()]).unwrap();
        let full = law
            .interact(
                &HolonState::new(ints(&[1, 0])),
                &[],
                &ReceiverFace::receiver_state(1, 1).unwrap(),
                &receipt,
            )
            .unwrap();
        let returned = full.step().unwrap();
        assert_eq!(returned.next_source(), &[rat(3, 5)]);
        assert_eq!(returned.next_receiver(), &[rat(4, 5)]);
        assert_eq!(returned.face(), &[rat(4, 5)]);
        assert_eq!(
            returned.stored_after().source.clone() - returned.stored_before().source.clone(),
            rat(-8, 25)
        );
        assert_eq!(
            returned.stored_after().receiver.clone() - returned.stored_before().receiver.clone(),
            rat(8, 25)
        );
        assert!(returned.balance().port.is_zero() && returned.balance().dissipated.is_zero());
        assert_eq!(full.receipt.readings(), &[integer(4)]);
    }

    /// `Holarchy/Reception.moving_receiver_rate_of_law`, over the solved step: the returned face
    /// is the face read at the reached state, `ρ(h, x⁺) = C_S x_S⁺ + C_R x_R⁺ + o + h c`, and the
    /// source's and the receiver's motions are `C_S h F_S(x̄)` and `C_R h F_R(x̄)`, with the law's
    /// field `F(x̄) = (Ω − M) x̄ + B u` computed from the medium's own matrices at the midpoint. The
    /// step from `(2, 1)` under `u = 1` reaches `(0, 3)`.
    #[test]
    fn a_moving_receivers_face_changes_by_three_terms() {
        let omega = integer_matrix(&[&[0, -1], &[1, 0]]).unwrap();
        let resistance = integer_matrix(&[&[1, 0], &[0, 0]]).unwrap();
        let input_map = integer_matrix(&[&[1], &[1]]).unwrap();
        let law = joint(&[&[0, -1], &[1, 0]], &resistance, &input_map, None);
        let (c_source, c_receiver, chart_rate) = (integer(2), integer(-3), integer(5));
        let face = ReceiverFace::new(
            ExactRatMatrix::new(vec![vec![c_source.clone()]]).unwrap(),
            ExactRatMatrix::new(vec![vec![c_receiver.clone()]]).unwrap(),
            ints(&[1]),
            vec![chart_rate.clone()],
        )
        .unwrap();
        let (state, input) = (HolonState::new(ints(&[2, 1])), ints(&[1]));
        let returned = law
            .interact(&state, &input, &face, &no_receipt(2))
            .unwrap()
            .forward
            .into_present()
            .unwrap();
        let h = law.law().step().clone();
        assert_eq!(
            (returned.next_source(), returned.next_receiver()),
            (&ints(&[0])[..], &ints(&[3])[..])
        );
        let read = face
            .read(returned.next_source(), returned.next_receiver())
            .unwrap();
        assert_eq!(returned.face(), &[&read[0] + &h * &chart_rate]);
        // The medium's field at the midpoint, `Q = 1`.
        let reached = returned.next_state();
        let midpoint = scale(
            &rat(1, 2),
            &add(&state.configuration, &reached.configuration),
        );
        let drift = sub(
            &omega.apply(&midpoint).unwrap(),
            &resistance.apply(&midpoint).unwrap(),
        );
        let field = add(&drift, &input_map.apply(&input).unwrap());
        let motion = returned.face_motion();
        assert_eq!(motion.source, vec![&c_source * &h * &field[0]]);
        assert_eq!(motion.receiver, vec![&c_receiver * &h * &field[1]]);
        assert_eq!(motion.chart, vec![&h * &chart_rate]);
        assert!(!motion.source[0].is_zero() && !motion.receiver[0].is_zero());
    }

    /// `Holarchy/Reception.singular_step_refused`, `interact_ok_iff`: the active pair `ẋ = x` at step
    /// `2` has the zero step matrix `1 − (2/2)·1`, so the step is refused, as inconsistent from a
    /// nonzero state and as undetermined from rest.
    #[test]
    fn a_singular_step_is_refused() {
        let active = joint(
            &[&[0, 0], &[0, 0]],
            &zero(2, 2),
            &zero(2, 0),
            Some(ExactRatMatrix::identity(2).unwrap()),
        );
        let law = JointLaw::new(
            ReferenceHolon::new(active.law().holon().clone(), integer(2), Scheme::Midpoint)
                .unwrap(),
            1,
        )
        .unwrap();
        let interact = |state: &[i64]| {
            law.interact(
                &HolonState::new(ints(state)),
                &[],
                &ReceiverFace::receiver_state(1, 1).unwrap(),
                &no_receipt(2),
            )
        };
        assert_eq!(interact(&[1, 0]), Err(HolonError::Inconsistent));
        assert_eq!(
            interact(&[0, 0]),
            Err(HolonError::NotUniquelySolvable { nullity: 2 })
        );
    }

    /// `Holarchy/Reception.unresolved_fibre_is_plural`: a face reading one of two receiver
    /// coordinates leaves the other unresolved.
    #[test]
    fn a_face_reading_one_coordinate_leaves_the_fibre_plural() {
        let port_holon = PortHolon::medium(
            &integer_matrix(&[&[0, -1, 0], &[1, 0, 0], &[0, 0, 0]]).unwrap(),
            &zero(3, 3),
            SymmetricForm::from_diagonal(vec![integer(1); 3]),
            &zero(3, 0),
            false,
        )
        .unwrap();
        let law = JointLaw::new(
            ReferenceHolon::new(
                Holon::new(port_holon).unwrap(),
                integer(1),
                Scheme::Midpoint,
            )
            .unwrap(),
            1,
        )
        .unwrap();
        let face = ReceiverFace::new(
            zero(1, 1),
            integer_matrix(&[&[1, 0]]).unwrap(),
            ints(&[0]),
            ints(&[0]),
        )
        .unwrap();
        let returned = law
            .interact(
                &HolonState::new(ints(&[1, 0, 0])),
                &[],
                &face,
                &no_receipt(3),
            )
            .unwrap()
            .forward
            .into_present()
            .unwrap();
        assert_eq!(returned.unresolved().directions, vec![ints(&[0, 1])]);
    }

    /// **A return is read against its operation's requirement** (G14). The passive joint step
    /// (pullback, deposit, order and phases declared absent) passes `Requirement::joint_step`, and
    /// `Requirement::none`; it is refused, with the producer's own declared reason, under a
    /// requirement that owes the covector or the material. An all-absent return is refused under a
    /// requirement that owes the forward, and passes where nothing is owed, each absence carrying
    /// its reason; an absence with no reason is refused even then.
    #[test]
    fn a_return_is_read_against_its_operations_requirement() {
        let law = joint(&[&[0, -1], &[1, 0]], &zero(2, 2), &zero(2, 0), None);
        let face = ReceiverFace::receiver_state(1, 1).unwrap();
        let returned = law
            .interact(
                &HolonState::at(ints(&[1, 0]), 1),
                &[],
                &face,
                &no_receipt(2),
            )
            .unwrap();
        assert_eq!(returned.validate(&Requirement::joint_step()), Ok(()));
        assert_eq!(returned.validate(&Requirement::none()), Ok(()));
        assert_eq!(
            returned.validate(&Requirement::all()),
            Err(ReturnRefusal::RequiredAbsent {
                part: ReturnPart::Pullback,
                reason: "a joint step returns no covector"
            })
        );
        assert_eq!(
            returned.validate(&Requirement::forward_only().and(ReturnPart::Deposit)),
            Err(ReturnRefusal::RequiredAbsent {
                part: ReturnPart::Deposit,
                reason: "a joint step stages no material; its deposition work is in its balance"
            })
        );
        assert!(
            returned
                .clone()
                .validated(&Requirement::joint_step())
                .is_ok()
        );
        let empty: InteractionReturn<JointStep, (), (), (), ()> = InteractionReturn {
            forward: Component::Absent("no step was solved"),
            pullback: Component::Absent("no covector"),
            deposit: Component::Absent("no material"),
            order: Component::Absent("no source order"),
            phases: Component::Absent("no receiving phases"),
            receipt: (),
        };
        assert_eq!(
            empty.validate(&Requirement::forward_only()),
            Err(ReturnRefusal::RequiredAbsent {
                part: ReturnPart::Forward,
                reason: "no step was solved"
            })
        );
        assert_eq!(
            empty.validate(&Requirement::joint_step().and(ReturnPart::Phases)),
            Err(ReturnRefusal::RequiredAbsent {
                part: ReturnPart::Forward,
                reason: "no step was solved"
            })
        );
        assert_eq!(empty.validate(&Requirement::none()), Ok(()));
        let unexplained = InteractionReturn {
            order: Component::Absent(""),
            ..empty.clone()
        };
        assert_eq!(
            unexplained.validate(&Requirement::none()),
            Err(ReturnRefusal::UndeclaredAbsence {
                part: ReturnPart::Order
            })
        );
        assert_eq!(
            Requirement::all().and(ReturnPart::Forward),
            Requirement::all()
        );
        assert!(
            ReturnPart::ALL
                .iter()
                .all(|part| Requirement::all().requires(*part)
                    && !Requirement::none().requires(*part))
        );
        assert!(Requirement::storage_return().requires(ReturnPart::Deposit));
        assert!(!Requirement::storage_return().requires(ReturnPart::Pullback));
    }
}
