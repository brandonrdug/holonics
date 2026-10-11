//! Continuation of the reached joint state, bound to its producer, source and clock.
//!
//! [agent-inferred] A boundary owner declares its admitted source and clock once. Cloning that
//! binding retains their identity; equal numerical values do not identify two sources or clocks.
//! This checks continuation provenance, not the boundary's source-to-law derivation. That
//! derivation, the comparison covector and the material selection remain the consumer's laws.
//! No passage archive is retained: only the current state, constitution and clock are carried.
//!
//! [definition; agent-inferred, October 11; G14, the cross-medium record] **An issued comparison**
//! ([`IssuedComparison`]) is the one binding between a producer, a comparison and the return read
//! from it. [`JointProducer::compare`] issues it from the producer's own law, source and clock
//! identities, the receiver chart that reads it ([`ReceiptLaw`], by value), the consumer's
//! **declaration** of the producing law (a value `K`), the comparison's baseline `φ` and the
//! consumer's differential payload `D`.
//! - [`JointProducer::answer`] issues the return ([`ComparisonReturn`]) for that comparison, with
//!   the same baseline and receiver chart; [`ComparisonReturn::answers`] says whether a return is a
//!   comparison's, by identity.
//! - [`JointProducer::check_publication`] is the public check a publication consumer calls: it
//!   refuses a return this producer did not issue, on its present law and receiver chart, at a state
//!   bound to it. [`JointProducer::return_storage_under`] calls it and then takes the return **by
//!   value** to publish a storage successor. Both types are owned values (no borrow, no lifetime), so
//!   a consumer that stages its deposit at another call carries the binding into the staging and
//!   checks it where it publishes; nothing assumes synchronous consumption.
//! - [`IssuedComparison`] and [`ComparisonReturn`] are neither `Clone` nor `Copy`. The one-time
//!   claim is exactly this: a return is consumed once per issued binding value, by value at
//!   `return_storage_under`. A cloned producer issuing an equal replacement is a new issuance, refused
//!   only where the occurrence identity (the law, source and clock) differs; whether producers should
//!   be clonable is a separate question.
//! - Equal primal trajectories do not identify a coordinate return: banks whose incidence rows are
//!   swapped have the same `C` and `K` and the same trajectories, and swapped covectors. A comparison
//!   is therefore consumed only by the producer that issued it. [`JointProducer::recompare`] is the
//!   one other road: a **current-producer comparison**, issued by this producer afresh for a
//!   comparison of an equal declaration, with the baseline and receiver chart equal. Its payload is
//!   the consumer's own response under the current law, never a foreign endpoint reversed.
//!
//! **What this layer guarantees, and what it does not.** `compare` accepts the caller's baseline and
//! payload, `answer` the caller's return payload, and `return_storage_under` checks the issued
//! identity and then delegates to [`JointProducer::return_storage`]: provenance (which producer, law,
//! source, clock and receiver chart issued what) and the same-chart storage certificate are the
//! guarantees. The numerical relation between the baseline `φ` and the differential (`g = ∂φ/∂w`)
//! is the consumer's: the acoustic passage derives both from its own executed accumulation and keeps
//! its payload private. The declared constitutive and trust boundary is the consumer's declaration
//! `K`, baseline, payload and receipt law; the checks made here are the identity of the law, source
//! and clock (`Arc` pointers), equality of the receiver chart, equality of the baseline in `answer`,
//! and, for `recompare`, equality of the declaration, chart and baseline.
//!
//! The first and only consumer today is the acoustic cross-medium passage. The HNN keeps its own
//! `Comparison` (`hnn::reference`), sealed and Field-specific with asynchronous issuer staging; it
//! shares with the passage only the lobe/grain halving law (`holon::deposition`). The HNN's adoption
//! of [`IssuedComparison`] is open, and its missing term is named: the provenance core of its
//! comparison would hold an issued comparison. The comparison deliberately does not bind the
//! opening commit that the HNN's `Comparison` binds: a consumer whose motion is linear in state and
//! source has a news independent of the carried opening, and says so by checking it where it issues.
//! The reading it was issued at is kept ([`IssuedComparison::opened`]) and is not enforced.
//!

use std::sync::Arc;

use num_bigint::BigUint;

use super::*;
use crate::holon::deposition::CommittedEnergyBound;
use crate::holon::element::storage_energy;
use crate::navigator::Clock;
use crate::ratio::linear::inertia::inertia;

/// An admitted joint-law producer with its boundary source and clock identities.
#[derive(Debug)]
pub struct JointProducer<S> {
    law: Arc<JointLaw>,
    source: Arc<S>,
    clock: Arc<Clock>,
}

impl<S> Clone for JointProducer<S> {
    fn clone(&self) -> Self {
        Self {
            law: self.law.clone(),
            source: self.source.clone(),
            clock: self.clock.clone(),
        }
    }
}

/// The current reached physical state, with the law that will continue it. No public constructor.
#[derive(Debug)]
pub struct BoundJointState<S> {
    producer: JointProducer<S>,
    state: HolonState,
    clock: Clock,
}

impl<S> BoundJointState<S> {
    pub fn state(&self) -> &HolonState {
        &self.state
    }
    pub fn clock(&self) -> &Clock {
        &self.clock
    }
}

/// A solved joint step and its bound continuation. The existing step owns all balance readings.
#[derive(Debug)]
pub struct BoundJointStep<S> {
    step: JointStep,
    reached: BoundJointState<S>,
}

impl<S> BoundJointStep<S> {
    pub fn step(&self) -> &JointStep {
        &self.step
    }
    pub fn reached(&self) -> &BoundJointState<S> {
        &self.reached
    }
}

/// Storage work at one reached point, distinct from the preceding passage's balance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StorageReturn {
    pub before: Rat,
    pub after: Rat,
    pub work: Rat,
    pub epsilon: Rat,
}

impl<S> JointProducer<S> {
    /// Bind an already admitted source law to its boundary owner's source and clock. The source
    /// must remain immutable. This does not authenticate foreign data or prove its encoding.
    pub fn declared(law: JointLaw, source: Arc<S>, clock: Arc<Clock>) -> Result<Self, HolonError> {
        if law.law().holon().pump().is_some() {
            return Err(HolonError::Unsupported {
                what: "a joint continuation binding",
                reason: "a pumped law needs its own phase and section binding",
            });
        }
        if law.law().step() != clock.step() {
            return Err(HolonError::ConformanceFailed {
                what: "the joint law uses the bound clock step",
            });
        }
        Ok(Self {
            law: Arc::new(law),
            source,
            clock,
        })
    }

    pub fn law(&self) -> &JointLaw {
        &self.law
    }

    fn check_boundary(&self, source: &Arc<S>, clock: &Arc<Clock>) -> Result<(), HolonError> {
        if !Arc::ptr_eq(&self.source, source) {
            return Err(HolonError::ConformanceFailed {
                what: "the continuation belongs to this source",
            });
        }
        if !Arc::ptr_eq(&self.clock, clock) {
            return Err(HolonError::ConformanceFailed {
                what: "the continuation belongs to this clock",
            });
        }
        Ok(())
    }

    fn check_reached(
        &self,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
    ) -> Result<(), HolonError> {
        self.check_boundary(source, clock)?;
        if !Arc::ptr_eq(&self.law, &reached.producer.law)
            || !Arc::ptr_eq(&self.source, &reached.producer.source)
            || !Arc::ptr_eq(&self.clock, &reached.producer.clock)
        {
            return Err(HolonError::ConformanceFailed {
                what: "the reached state belongs to this producer",
            });
        }
        Ok(())
    }

    /// Open at the boundary clock's actual reading, not a caller-chosen later commit.
    pub fn open(
        &self,
        state: HolonState,
        source: &Arc<S>,
        clock: &Arc<Clock>,
    ) -> Result<BoundJointState<S>, HolonError> {
        self.check_boundary(source, clock)?;
        if BigUint::from(state.commit) != clock.ticks() {
            return Err(HolonError::ConformanceFailed {
                what: "the opening commit is the bound clock reading",
            });
        }
        if state.configuration.len() != self.law.law().holon().counts().storage {
            return Err(HolonError::Shape {
                what: "bound joint state",
                expected: self.law.law().holon().counts().storage,
                found: state.configuration.len(),
            });
        }
        Ok(BoundJointState {
            producer: self.clone(),
            state,
            clock: (**clock).clone(),
        })
    }

    /// Solve the existing joint interaction from the reached state and advance its clock once.
    pub fn interact(
        &self,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        input: &[Rat],
        face: &ReceiverFace,
        receipt: &ReceiptLaw,
    ) -> Result<InteractionReturn<BoundJointStep<S>>, HolonError> {
        self.check_reached(reached, source, clock)?;
        let returned = self.law.interact(&reached.state, input, face, receipt)?;
        let step = returned
            .forward
            .into_present()
            .ok_or(HolonError::ConformanceFailed {
                what: "joint reception returned its solved step",
            })?;
        let state = step.next_state();
        let mut next_clock = reached.clock.clone();
        next_clock.advance(&BigUint::from(1u8));
        if BigUint::from(state.commit) != next_clock.ticks() {
            return Err(HolonError::ConformanceFailed {
                what: "the solved commit and clock advance together",
            });
        }
        let bound = InteractionReturn {
            forward: Component::Present(BoundJointStep {
                step,
                reached: BoundJointState {
                    producer: self.clone(),
                    state,
                    clock: next_clock,
                },
            }),
            pullback: returned.pullback,
            deposit: returned.deposit,
            order: returned.order,
            phases: returned.phases,
            receipt: returned.receipt,
        };
        // [G14] A bound step returns its forward, with the joint step's declared absences.
        Ok(bound.validated(&Requirement::joint_step())?)
    }

    /// Check a consumer's storage-only successor and return the *same* physical state under it.
    /// No dynamics are solved here, no covector is invented, and the clock does not advance.
    /// Pumped or recharted returns are refused by this specialization, not approximated.
    pub fn return_storage(
        &self,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        successor: JointLaw,
        epsilon: Rat,
        receipt: &ReceiptLaw,
    ) -> Result<
        (
            Self,
            InteractionReturn<BoundJointState<S>, (), StorageReturn>,
        ),
        HolonError,
    > {
        self.check_reached(reached, source, clock)?;
        let old = self.law.law().holon();
        let new = successor.law().holon();
        let a = old.port_holon();
        let b = new.port_holon();
        if old.pump().is_some()
            || new.pump().is_some()
            || self.law.source_extent() != successor.source_extent()
            || self.law.law().step() != successor.law().step()
            || self.law.law().scheme() != successor.law().scheme()
            || a.counts() != b.counts()
            || a.dirac() != b.dirac()
            || a.resistance() != b.resistance()
            || old.active() != new.active()
            || old.ports() != new.ports()
            || old.complex() != new.complex()
            || old.connection() != new.connection()
            || old.interior() != new.interior()
            || old.port_faces() != new.port_faces()
            || old.navigators() != new.navigators()
            || old.restrictions() != new.restrictions()
        {
            return Err(HolonError::Unsupported {
                what: "a storage-only return",
                reason: "the successor also changes the chart, coupling, clock or other element relations",
            });
        }
        if inertia(a.storage()).negative > 0 || inertia(b.storage()).negative > 0 {
            return Err(HolonError::ConformanceFailed {
                what: "both storage forms are nonnegative",
            });
        }
        CommittedEnergyBound::certify_deposit(a.storage(), b.storage(), &epsilon)?;
        let x = &reached.state.configuration;
        let before = storage_energy(a.storage(), x)?;
        let after = storage_energy(b.storage(), x)?;
        let work = storage_energy(
            &matrix_form(&form_matrix(b.storage()).subtract(&form_matrix(a.storage()))?)?,
            x,
        )?;
        if &after - &before != work {
            return Err(HolonError::ConformanceFailed {
                what: "storage work equals the same-state energy difference",
            });
        }
        let producer = Self {
            law: Arc::new(successor),
            source: self.source.clone(),
            clock: self.clock.clone(),
        };
        let returned = InteractionReturn {
            forward: Component::Present(BoundJointState {
                producer: producer.clone(),
                state: reached.state.clone(),
                clock: reached.clock.clone(),
            }),
            pullback: Component::Absent("storage work does not certify a comparison covector"),
            deposit: Component::Present(StorageReturn {
                before,
                after,
                work,
                epsilon,
            }),
            order: Component::Absent("a storage return reads no source order"),
            phases: Component::Absent("a storage return advances no receiving phase"),
            receipt: receipt.receive(x)?,
        };
        // [G14] A storage return owes its forward and its deposit.
        Ok((
            producer,
            returned.validated(&Requirement::storage_return())?,
        ))
    }
}

// -------------------------------------------------------------------------------------------
// the issued comparison

/// What a producer issued: the producer's identities, the consumer's declaration of the producing
/// law, the receiver chart, the clock reading it was issued at, the baseline and the payload.
#[derive(Debug)]
struct Issued<S, K, D> {
    producer: JointProducer<S>,
    declaration: K,
    receipt: ReceiptLaw,
    opened: BigUint,
    baseline: Rat,
    payload: D,
}

/// [definition; agent-inferred, October 11] **A comparison issued by a producer** (module header).
/// It is neither `Clone` nor `Copy`: a return answers the issued comparison by identity, never an
/// equal value.
#[derive(Debug)]
pub struct IssuedComparison<S, K, D> {
    issued: Arc<Issued<S, K, D>>,
}

impl<S, K, D> IssuedComparison<S, K, D> {
    /// The consumer's declaration of the law the comparison was produced under.
    pub fn declaration(&self) -> &K {
        &self.issued.declaration
    }

    /// The comparison's baseline `φ`, as issued.
    pub fn baseline(&self) -> &Rat {
        &self.issued.baseline
    }

    /// The consumer's differential payload.
    pub fn payload(&self) -> &D {
        &self.issued.payload
    }

    /// The receiver chart that reads the comparison.
    pub fn receipt(&self) -> &ReceiptLaw {
        &self.issued.receipt
    }

    /// The bound clock's reading when the comparison was issued (not enforced; module header).
    pub fn opened(&self) -> &BigUint {
        &self.issued.opened
    }
}

/// [definition; agent-inferred, October 11] **A return issued for a comparison** (module header):
/// the comparison it answers (by identity) and the consumer's return payload. It is neither `Clone`
/// nor `Copy`, and [`JointProducer::return_storage_under`] consumes it.
#[derive(Debug)]
pub struct ComparisonReturn<S, K, D, R> {
    issued: Arc<Issued<S, K, D>>,
    payload: R,
}

impl<S, K, D, R> ComparisonReturn<S, K, D, R> {
    /// The answered comparison's differential payload.
    pub fn comparison_payload(&self) -> &D {
        &self.issued.payload
    }

    /// The answered comparison's baseline.
    pub fn baseline(&self) -> &Rat {
        &self.issued.baseline
    }

    /// The consumer's return payload.
    pub fn payload(&self) -> &R {
        &self.payload
    }

    /// Whether this return answers `comparison` (by identity, never by equal value).
    pub fn answers(&self, comparison: &IssuedComparison<S, K, D>) -> bool {
        Arc::ptr_eq(&self.issued, &comparison.issued)
    }
}

impl<S> JointProducer<S> {
    /// Whether this producer, on its present law, source and clock, issued `comparison`. A
    /// storage successor is a new law, so a comparison of the predecessor is no longer its.
    pub fn issued<K, D>(&self, comparison: &IssuedComparison<S, K, D>) -> bool {
        let issuer = &comparison.issued.producer;
        Arc::ptr_eq(&self.law, &issuer.law)
            && Arc::ptr_eq(&self.source, &issuer.source)
            && Arc::ptr_eq(&self.clock, &issuer.clock)
    }

    fn check_issued<K, D>(
        &self,
        comparison: &IssuedComparison<S, K, D>,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        receipt: &ReceiptLaw,
    ) -> Result<(), HolonError> {
        self.check_issued_for(&comparison.issued, reached, source, clock, receipt)
    }

    fn check_issued_for<K, D>(
        &self,
        issued: &Arc<Issued<S, K, D>>,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        receipt: &ReceiptLaw,
    ) -> Result<(), HolonError> {
        self.check_reached(reached, source, clock)?;
        let issuer = &issued.producer;
        if !(Arc::ptr_eq(&self.law, &issuer.law)
            && Arc::ptr_eq(&self.source, &issuer.source)
            && Arc::ptr_eq(&self.clock, &issuer.clock))
        {
            return Err(HolonError::ConformanceFailed {
                what: "the comparison was issued by this producer on its present law",
            });
        }
        if issued.receipt != *receipt {
            return Err(HolonError::ConformanceFailed {
                what: "the comparison is read through the receiver chart that issued it",
            });
        }
        Ok(())
    }

    fn issue<K, D>(
        &self,
        reached: &BoundJointState<S>,
        receipt: &ReceiptLaw,
        declaration: K,
        baseline: Rat,
        payload: D,
    ) -> IssuedComparison<S, K, D> {
        IssuedComparison {
            issued: Arc::new(Issued {
                producer: self.clone(),
                declaration,
                receipt: receipt.clone(),
                opened: reached.clock.ticks(),
                baseline,
                payload,
            }),
        }
    }

    /// **Issue a comparison** at the reached state: bound to this producer's law, source and clock,
    /// to the receiver chart `receipt`, to the consumer's `declaration` of the producing law, and
    /// carrying its baseline and differential payload.
    #[allow(clippy::too_many_arguments)]
    pub fn compare<K, D>(
        &self,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        receipt: &ReceiptLaw,
        declaration: K,
        baseline: Rat,
        payload: D,
    ) -> Result<IssuedComparison<S, K, D>, HolonError> {
        self.check_reached(reached, source, clock)?;
        Ok(self.issue(reached, receipt, declaration, baseline, payload))
    }

    /// **A current-producer comparison**: this producer's own comparison, issued afresh, for a
    /// comparison `foreign` another producer issued under an equal declaration, receiver chart and
    /// baseline. `payload` is the consumer's response under this producer's present law; nothing of
    /// the foreign payload is carried. Refused when the declaration, chart or baseline differ.
    #[allow(clippy::too_many_arguments)]
    pub fn recompare<K: PartialEq, D>(
        &self,
        foreign: &IssuedComparison<S, K, D>,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        receipt: &ReceiptLaw,
        declaration: K,
        baseline: Rat,
        payload: D,
    ) -> Result<IssuedComparison<S, K, D>, HolonError> {
        self.check_reached(reached, source, clock)?;
        if foreign.issued.declaration != declaration {
            return Err(HolonError::ConformanceFailed {
                what: "a current-producer comparison re-issues a comparison of an equal declaration",
            });
        }
        if foreign.issued.receipt != *receipt {
            return Err(HolonError::ConformanceFailed {
                what: "a current-producer comparison is read through the receiver chart that issued the original",
            });
        }
        if foreign.issued.baseline != baseline {
            return Err(HolonError::ConformanceFailed {
                what: "a current-producer comparison has the baseline the original issued",
            });
        }
        Ok(self.issue(reached, receipt, declaration, baseline, payload))
    }

    /// **Issue the return** for a comparison this producer issued: refused for another producer's
    /// comparison, another receiver chart, or a return read from another baseline.
    #[allow(clippy::too_many_arguments)]
    pub fn answer<K, D, R>(
        &self,
        comparison: &IssuedComparison<S, K, D>,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        receipt: &ReceiptLaw,
        baseline: &Rat,
        payload: R,
    ) -> Result<ComparisonReturn<S, K, D, R>, HolonError> {
        self.check_issued(comparison, reached, source, clock, receipt)?;
        if comparison.issued.baseline != *baseline {
            return Err(HolonError::ConformanceFailed {
                what: "a return reads the baseline its comparison issued",
            });
        }
        Ok(ComparisonReturn {
            issued: Arc::clone(&comparison.issued),
            payload,
        })
    }

    /// **The publication check**: refused unless `answered` answers a comparison this producer issued
    /// (its law, source and clock identities) on its present law, through the receiver chart
    /// `receipt`, with `reached` bound to this producer. A consumer that stages a publication at
    /// another call calls it where it publishes; [`Self::return_storage_under`] calls it.
    pub fn check_publication<K, D, R>(
        &self,
        answered: &ComparisonReturn<S, K, D, R>,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        receipt: &ReceiptLaw,
    ) -> Result<(), HolonError> {
        self.check_issued_for(&answered.issued, reached, source, clock, receipt)
    }

    /// **Publish a storage successor under a return** this producer issued, on its present law
    /// ([`Self::check_publication`], then [`Self::return_storage`]), consuming the return: once per
    /// issued binding value.
    #[allow(clippy::too_many_arguments)]
    pub fn return_storage_under<K, D, R>(
        &self,
        answered: ComparisonReturn<S, K, D, R>,
        reached: &BoundJointState<S>,
        source: &Arc<S>,
        clock: &Arc<Clock>,
        successor: JointLaw,
        epsilon: Rat,
        receipt: &ReceiptLaw,
    ) -> Result<
        (
            Self,
            InteractionReturn<BoundJointState<S>, (), StorageReturn>,
        ),
        HolonError,
    > {
        self.check_publication(&answered, reached, source, clock, receipt)?;
        self.return_storage(reached, source, clock, successor, epsilon, receipt)
    }
}

#[cfg(test)]
mod tests;
