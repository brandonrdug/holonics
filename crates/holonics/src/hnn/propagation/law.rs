//! **The ring element and the contact transit as Holon laws** (L5, the first part: every executing
//! medium implements the one Holon law; Refs #73 #63).
//!
//! [definition; agent-inferred, October 11] The word's two local stages are the advances of two
//! Holons, each at its operands fixed at the cut, through the solve the word executes:
//! - [`RingElementLaw`]: the element step `(I − ½K)s′ = (I + ½K)b + W_c c` ([`element_step`]) is the
//!   implicit-midpoint word, `h = 1`, of the medium `ẋ = (Ω − R)x + W_c c` on the storage wave
//!   (`Q = 1`, `Ω = K − W_s` its skew part, `R = −W_s`), the contrast `c` the external effort on the
//!   input `W_c`;
//! - [`ContactTransitLaw`]: the transit on its channel is the implicit-midpoint word of the
//!   descriptor medium on `x = (u, w)`, `M ẋ = (J − R)Q x + B α`, with `M = diag(1, C_a)`,
//!   `Q = diag(K_a, 1)`, `J = [[0, 1], [−1, 0]]`, `R = diag(0, D_a + (2/G_a)1)` (the contact's
//!   dissipation and the two wave ports' resistance) and `B α = (0, α_g − α_h)`. The descriptor
//!   mass states a singular `C_a` (pure transmission at `C_a = 0`) as it is: no momentum chart, no
//!   `C_a⁻¹`. The midpoint solve is unique, since its matrix on `w⁺` is `½M_a ⪰ (h/G_a)1`.
//!
//! On a chart the executed solve `X̂` leaves the storage equation's residual: `r_c = Δx − Kx̄ − W_c c`
//! on the element (Lean `HNN/LatticeWord.cayley_chart_energy` on the full element, owed in #62) and
//! `r_c = (0, m_a ζ̂ − right)` on the transit; the balance reports `⟨ē, r_c⟩` as its residual, within
//! the certificate's bound ([`crate::holon::law::DeclaredAdvance`],
//! `holon::conformance::check_declared_advance`). Under the exact law each is the reference law's
//! advance (`holon::conformance::check_reference_agreement`).
//!
//! [definition; agent-inferred] **Which Holon.** Each law's Holon is the medium its stage is the
//! midpoint word of, in the word's scattering variables (the storage wave; the channel waves).
//! The field's mount chart ([`crate::hnn::Field::holarchy`]) is the continuous Holarchy of the same
//! constitution (the ring with its contact-end ports and its contrast port as an active relation;
//! the bare contact in its storage factor's chart); the junction Swing is the scattering form of its
//! gluing. The two charts are not claimed equal here: the junction as a Holon law, which would make
//! the tick the advance of the field's Holarchy, is the next part of L5.
//!
//! [definition; agent-inferred] **What the laws refuse.** `interconnect` and `receive`: the join of
//! two stages is not a stage (its law is the reference law on the joined Holarchy), and reception
//! joins a receiver into one Dirac solve, which the local stage does not take. The split of the
//! reached state onto the word's transients' lattice is the word's carrier, outside the stage's law;
//! [`super::TickBalance`] reports it.

use num_traits::{One, Zero};

use super::{
    ContactOperands, ElementStep, RingOperands, Transit, channel_right, channel_update,
    element_step, transit_defect,
};
use crate::hnn::HnnError;
use crate::holarchy::Gluing;
use crate::holon::law::{
    Advance, Declaration, DeclaredAdvance, EnergyBalance, HolonLaw, Scheme, StepSolve,
};
use crate::holon::port::Bond;
use crate::holon::{Holon, HolonError, HolonState, KindBonds, PortHolon};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::SymmetricForm;
use crate::ratio::linear::vector::{add, block_diagonal, dot, matrix, neg, scale, sub, zeros};
use crate::ratio::{Rat, integer, rat};
use crate::receiver::receipt::ReceiptLaw;
use crate::receiver::reception::{InteractionReturn, JointStep};

/// An executed stage's refusal, read as the Holon law's.
fn holon_error(error: HnnError) -> HolonError {
    match error {
        HnnError::Holon(error) => error,
        HnnError::Linear(error) => HolonError::Linear(error),
        HnnError::Shape {
            what,
            expected,
            found,
        } => HolonError::Shape {
            what,
            expected,
            found,
        },
        _ => HolonError::Unsupported {
            what: "the executed stage",
            reason: "its solve refused the operand",
        },
    }
}

fn shape(what: &'static str, expected: usize, found: usize) -> Result<(), HolonError> {
    if expected == found {
        Ok(())
    } else {
        Err(HolonError::Shape {
            what,
            expected,
            found,
        })
    }
}

fn next_commit(state: &HolonState, configuration: Vec<Rat>) -> Result<HolonState, HolonError> {
    state
        .committed(configuration)
        .map_err(|_| HolonError::Unsupported {
            what: "a commit past the commit counter",
            reason: "the counter's carrier is exhausted",
        })
}

fn identity_form(extent: usize) -> Result<SymmetricForm, HolonError> {
    Ok(SymmetricForm::from_rows(
        (0..extent)
            .map(|i| {
                (0..extent)
                    .map(|j| if i == j { Rat::one() } else { Rat::zero() })
                    .collect()
            })
            .collect(),
    )?)
}

fn joined_refusal<T>() -> Result<T, HolonError> {
    Err(HolonError::Unsupported {
        what: "interconnecting executed stages",
        reason: "the join of two stages is not a stage; its law is the reference law on the joined Holarchy",
    })
}

fn reception_refusal<T>() -> Result<T, HolonError> {
    Err(HolonError::Unsupported {
        what: "reception at an executed stage",
        reason: "reception joins a receiver into one Dirac solve, which the local stage does not take",
    })
}

// -------------------------------------------------------------------------------------------
// the ring element

/// [definition; agent-inferred, October 11] **The ring element as a Holon law**: its operands at
/// the cut and the medium whose implicit-midpoint word (`h = 1`) the element step is. The state is
/// the storage wave `b` the junction returns, the input the contrast `c`; the advance is
/// [`element_step`] through the executed solve (exact, or its certified chart).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingElementLaw {
    ring: RingOperands,
    holon: Holon,
}

impl RingElementLaw {
    /// The law of a ring's operands: the medium `Ω = K − W_s`, `R = −W_s`, `Q = 1`, input `W_c`.
    pub fn new(ring: RingOperands) -> Result<Self, HnnError> {
        let skew = ring.element().subtract(ring.passive())?;
        let resistance = ring.passive().scaled(&-Rat::one());
        let medium = PortHolon::medium(
            &skew,
            &resistance,
            identity_form(ring.width())?,
            ring.contrast(),
            false,
        )?;
        Ok(Self {
            holon: Holon::new(medium)?,
            ring,
        })
    }

    pub fn ring(&self) -> &RingOperands {
        &self.ring
    }

    /// The word of one executed element step: the storage flow `−(s′ − b)`, the midpoint effort
    /// `x̄`, the resistive bond `(x̄, W_s x̄)`, the input's `(W_cᵀ x̄, c)`; the balance's
    /// dissipation `−⟨x̄, W_s x̄⟩`, port power `⟨x̄, W_c c⟩` and residual the chart term.
    fn word(
        &self,
        state: &HolonState,
        input: &[Rat],
        step: &ElementStep,
    ) -> Result<Advance, HolonError> {
        let wave = &state.configuration;
        let storage = Bond::new(neg(&sub(&step.next, wave)), step.midpoint.clone())?;
        let resistive = Bond::new(
            step.midpoint.clone(),
            self.ring.passive().apply(&step.midpoint)?,
        )?;
        let external = Bond::new(self.ring.contrast_transpose(&step.midpoint), input.to_vec())?;
        let bond = self.holon.port_holon().assemble(&KindBonds {
            storage,
            resistive,
            external,
            active: Bond::zero(0),
        })?;
        let half = rat(1, 2);
        let balance = EnergyBalance::closed(
            &half * dot(&step.next, &step.next) - &half * dot(wave, wave),
            -step.resist.clone(),
            step.drive.clone(),
            Rat::zero(),
            Rat::zero(),
            Rat::zero(),
        );
        Ok(Advance {
            state: next_commit(state, step.next.clone())?,
            bond,
            balance,
        })
    }

    fn step(&self, state: &HolonState, input: &[Rat]) -> Result<ElementStep, HolonError> {
        let n = self.ring.width();
        shape("element storage wave", n, state.configuration.len())?;
        shape("element contrast", n, input.len())?;
        element_step(&self.ring, &state.configuration, input).map_err(holon_error)
    }
}

impl HolonLaw for RingElementLaw {
    fn holon(&self) -> &Holon {
        &self.holon
    }

    fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError> {
        let step = self.step(state, input)?;
        self.word(state, input, &step)
    }

    fn interconnect(&self, _other: &Self, _gluing: &Gluing) -> Result<Self, HolonError> {
        joined_refusal()
    }

    fn receive(
        &self,
        _state: &HolonState,
        _input: &[Rat],
        _reader: &ExactRatMatrix,
        _receipt: &ReceiptLaw,
    ) -> Result<InteractionReturn<JointStep>, HolonError> {
        reception_refusal()
    }

    fn declaration(&self) -> Result<Declaration, HolonError> {
        Ok(Declaration {
            scheme: Scheme::Midpoint,
            step: Rat::one(),
            solve: if self.ring.chart().is_some() {
                StepSolve::Charted
            } else {
                StepSolve::Exact
            },
        })
    }

    /// The chart's residual `r_c = (s′ − b) − K x̄ − W_c c`, read at the executed step, and the
    /// element's certified bound `‖x̄‖₁ δ ‖2b + W_c c‖∞`.
    fn declared_advance(
        &self,
        state: &HolonState,
        input: &[Rat],
    ) -> Result<DeclaredAdvance, HolonError> {
        let step = self.step(state, input)?;
        let advance = self.word(state, input, &step)?;
        let chart = sub(
            &sub(
                &sub(&step.next, &state.configuration),
                &self.ring.element().apply(&step.midpoint)?,
            ),
            &self.ring.contrast().apply(input)?,
        );
        Ok(DeclaredAdvance {
            advance,
            scheme: zeros(self.ring.width()),
            chart,
            bound: step.bound,
        })
    }
}

// -------------------------------------------------------------------------------------------
// the contact transit

/// [definition; agent-inferred, October 11] **The contact transit as a Holon law**: its operands at
/// the cut, the hop `h`, and the descriptor medium on `(u, w)` whose implicit-midpoint word the
/// transit on its channel is. The input is the channel waves `(α_g, α_h)`; the advance is the
/// transit's solve and update through the executed solve of `m_a`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactTransitLaw {
    contact: ContactOperands,
    step: Rat,
    holon: Holon,
}

impl ContactTransitLaw {
    /// The law of a contact's operands at hop `h`: `M = diag(1, C)`, `Q = diag(K, 1)`,
    /// `J = [[0, 1], [−1, 0]]`, `R = diag(0, D + (2/G)1)`, `B = [[0, 0], [1, −1]]`.
    pub fn new(contact: ContactOperands, step: Rat) -> Result<Self, HnnError> {
        let k = contact.width();
        let (storage, stiffness, dissipation) = contact.forms();
        let zero = ExactRatMatrix::zero(k, k)?;
        let unit = ExactRatMatrix::identity(k)?;
        let exchange = crate::ratio::linear::vector::from_blocks(
            &zero,
            &unit,
            &unit.scaled(&-Rat::one()),
            &zero,
        )?;
        let port = unit.scaled(&(integer(2) / contact.conductance()));
        let resistance = block_diagonal(&zero, &dissipation.add(&port)?)?;
        let form = block_diagonal(stiffness, &unit)?;
        let energy = SymmetricForm::from_rows(
            (0..2 * k)
                .map(|i| (0..2 * k).map(|j| form.get(i, j).cloned()).collect())
                .collect::<Result<Vec<Vec<Rat>>, _>>()?,
        )
        .map_err(HolonError::from)?;
        let input = matrix(2 * k, 2 * k, |row, column| {
            if row < k {
                Rat::zero()
            } else if column == row - k {
                Rat::one()
            } else if column == row {
                -Rat::one()
            } else {
                Rat::zero()
            }
        })?;
        let medium = PortHolon::medium(&exchange, &resistance, energy, &input, false)?;
        let holon = Holon::new(medium)?.with_mass(block_diagonal(&unit, storage)?)?;
        Ok(Self {
            contact,
            step,
            holon,
        })
    }

    pub fn contact(&self) -> &ContactOperands {
        &self.contact
    }

    /// The transit on the channel: the right side, the executed solve's `ζ̂` and the update.
    fn transit(
        &self,
        state: &HolonState,
        input: &[Rat],
    ) -> Result<(Vec<Rat>, Vec<Rat>, Transit), HolonError> {
        let k = self.contact.width();
        shape("contact state (u, w)", 2 * k, state.configuration.len())?;
        shape("channel waves (α_g, α_h)", 2 * k, input.len())?;
        let (u, w) = state.configuration.split_at(k);
        let (alpha_from, alpha_to) = input.split_at(k);
        let right = channel_right(&self.contact, &self.step, alpha_from, alpha_to, u, w);
        let solved = self.contact.solve.apply(&right).map_err(holon_error)?;
        let passed = channel_update(
            &self.contact,
            &self.step,
            &solved,
            alpha_from.to_vec(),
            alpha_to.to_vec(),
            u,
            w,
        );
        Ok((right, solved, passed))
    }

    /// The word of one transit: the storage flow `−M Δx/h = (−Δu/h, −C Δw/h)`, the midpoint effort
    /// `(K ū, ω)`, the resistive bond `((K ū, ω), (0, −(D + 2/G)ω))`, the channel's
    /// `((ω, −ω), α)`; the balance's dissipation `h⟨ω, (D + 2/G)ω⟩`, port power `h⟨ω, α_g − α_h⟩`
    /// and residual the chart term `⟨ω, m ζ̂ − right⟩`.
    fn word(
        &self,
        state: &HolonState,
        input: &[Rat],
        passed: &Transit,
    ) -> Result<Advance, HolonError> {
        let k = self.contact.width();
        let h = &self.step;
        let (u, w) = state.configuration.split_at(k);
        let (storage, stiffness, dissipation) = self.contact.forms();
        let rate = &passed.midpoint;
        let displacement = scale(&rat(1, 2), &add(u, &passed.displacement));
        let inverse_step = Rat::one() / h;
        let flow: Vec<Rat> = neg(&scale(&inverse_step, &sub(&passed.displacement, u)))
            .into_iter()
            .chain(neg(&scale(
                &inverse_step,
                &storage.apply(&sub(&passed.rate, w))?,
            )))
            .collect();
        let effort: Vec<Rat> = stiffness
            .apply(&displacement)?
            .into_iter()
            .chain(rate.iter().cloned())
            .collect();
        let port = scale(&(integer(2) / self.contact.conductance()), rate);
        let resisted: Vec<Rat> = zeros(k)
            .into_iter()
            .chain(neg(&add(&dissipation.apply(rate)?, &port)))
            .collect();
        let bond = self.holon.port_holon().assemble(&KindBonds {
            storage: Bond::new(flow, effort.clone())?,
            resistive: Bond::new(effort, resisted)?,
            external: Bond::new(
                rate.iter().cloned().chain(neg(rate)).collect(),
                input.to_vec(),
            )?,
            active: Bond::zero(0),
        })?;
        let energy = |u: &[Rat], w: &[Rat]| self.contact.energy(u, w).map_err(holon_error);
        let (alpha_from, alpha_to) = &passed.channel_in;
        let balance = EnergyBalance::closed(
            energy(&passed.displacement, &passed.rate)? - energy(u, w)?,
            &passed.dissipation + h * dot(rate, &port),
            h * dot(rate, &sub(alpha_from, alpha_to)),
            Rat::zero(),
            Rat::zero(),
            Rat::zero(),
        );
        let next: Vec<Rat> = passed
            .displacement
            .iter()
            .chain(&passed.rate)
            .cloned()
            .collect();
        Ok(Advance {
            state: next_commit(state, next)?,
            bond,
            balance,
        })
    }
}

impl HolonLaw for ContactTransitLaw {
    fn holon(&self) -> &Holon {
        &self.holon
    }

    fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError> {
        let (_, _, passed) = self.transit(state, input)?;
        self.word(state, input, &passed)
    }

    fn interconnect(&self, _other: &Self, _gluing: &Gluing) -> Result<Self, HolonError> {
        joined_refusal()
    }

    fn receive(
        &self,
        _state: &HolonState,
        _input: &[Rat],
        _reader: &ExactRatMatrix,
        _receipt: &ReceiptLaw,
    ) -> Result<InteractionReturn<JointStep>, HolonError> {
        reception_refusal()
    }

    fn declaration(&self) -> Result<Declaration, HolonError> {
        Ok(Declaration {
            scheme: Scheme::Midpoint,
            step: self.step.clone(),
            solve: if self.contact.chart().is_some() {
                StepSolve::Charted
            } else {
                StepSolve::Exact
            },
        })
    }

    /// The chart's residual `r_c = (0, m ζ̂ − right)` (the displacement row holds exactly) and the
    /// transit's certified bound `‖ω‖₁ δ ‖right‖∞` ([`transit_defect`] with no split).
    fn declared_advance(
        &self,
        state: &HolonState,
        input: &[Rat],
    ) -> Result<DeclaredAdvance, HolonError> {
        let (right, solved, passed) = self.transit(state, input)?;
        let advance = self.word(state, input, &passed)?;
        let k = self.contact.width();
        let chart = zeros(k)
            .into_iter()
            .chain(sub(&self.contact.operator_rows.apply(&solved), &right))
            .collect();
        let (_, bound) = transit_defect(
            &self.contact,
            &solved,
            &passed.midpoint,
            &right,
            &Rat::zero(),
        );
        Ok(DeclaredAdvance {
            advance,
            scheme: zeros(2 * k),
            chart,
            bound,
        })
    }
}
