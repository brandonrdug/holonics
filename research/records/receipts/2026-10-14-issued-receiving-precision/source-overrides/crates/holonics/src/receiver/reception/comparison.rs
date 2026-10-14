//! [definition; agent-inferred, October 11; G14; the cross-medium record; Codex's common-owner review]
//! **An issuance: the one provenance binding between a producer, a comparison and the return read from
//! it**, common to every producer that compares.
//!
//! A producer issues an [`Issuance`] from its own occurrence identity ([`Provenance`]), the receiving
//! chart `C` that reads the comparison, the consumer's declaration `K` of the producing law, the clock
//! reading it was issued at, and the consumer's payload `D`. A return for it is an [`IssuanceReturn`],
//! which answers that issuance by identity ([`IssuanceReturn::answers`]), never by equal value. A value
//! that a later operation must bind to the issuance holds an [`IssuanceWitness`], which confers no
//! authority and only identifies.
//!
//! The common guarantee is provenance, checked by [`check_publication`] where a consumer publishes:
//! the return answers an issuance that this producer issued on its present law ([`Provenance::same`]),
//! read through the same chart. Neither [`Issuance`] nor [`IssuanceReturn`] is `Clone` or `Copy`, and
//! both are owned values with no borrow, so a consumer that stages its publication at another call
//! carries the binding into the staging. One use is enforced exactly where a consumer consumes the
//! return by value; a producer issuing an equal replacement makes a new issuance, refused only where
//! the occurrence identity differs.
//!
//! What it does not guarantee: the numerical relation between a comparison and its differential is the
//! consumer's law (the acoustic passage derives its baseline and gradient from its own executed
//! accumulation; the HNN its covector from its Holon ratio). Each consumer's adapter law keeps its own
//! physics: the joint producer's law, source and clock identities and its receipt law with the
//! baseline `φ` (`receiver::reception::continuation`); the HNN's resident occurrence and published
//! material, its asynchronous issuer staging, its exact pending guard and opening checks
//! (`hnn::reference::Comparison`, `hnn::port`).
//!
//! Issuance is crate-private ([`Issuance::issue`]): a producer of this crate issues; nothing outside
//! constructs one.

use std::sync::Arc;

use num_bigint::BigUint;

/// [definition; agent-inferred, October 11] **A producer's occurrence identity**: two provenances are
/// the same producer on the same present law exactly when [`Provenance::same`] says so, by identity
/// (shared pointers, issued occurrences), never by equal value.
pub trait Provenance {
    fn same(&self, other: &Self) -> bool;
}

#[derive(Debug)]
struct Issued<P, C, K, D> {
    producer: P,
    chart: C,
    declaration: K,
    opened: BigUint,
    payload: D,
}

/// [definition; agent-inferred, October 11] **A comparison issued by a producer** (module header). It is
/// neither `Clone` nor `Copy`.
#[derive(Debug)]
pub struct Issuance<P, C, K, D> {
    issued: Arc<Issued<P, C, K, D>>,
}

impl<P: Provenance, C, K, D> Issuance<P, C, K, D> {
    /// Issue a comparison under `producer`'s occurrence (crate-private: a producer of this crate issues).
    pub(crate) fn issue(producer: P, chart: C, declaration: K, opened: BigUint, payload: D) -> Self {
        Self {
            issued: Arc::new(Issued {
                producer,
                chart,
                declaration,
                opened,
                payload,
            }),
        }
    }

    /// Whether `producer` issued this comparison on its present law.
    pub fn issued_by(&self, producer: &P) -> bool {
        self.issued.producer.same(producer)
    }

    /// The return answering this issuance, with the consumer's return payload (crate-private: the
    /// producer answers).
    pub(crate) fn answering<R>(&self, payload: R) -> IssuanceReturn<P, C, K, D, R> {
        IssuanceReturn {
            issued: Arc::clone(&self.issued),
            payload,
        }
    }
}

impl<P, C, K, D> Issuance<P, C, K, D> {
    /// The receiving chart that reads the comparison.
    pub fn chart(&self) -> &C {
        &self.issued.chart
    }

    /// The consumer's declaration of the law the comparison was produced under.
    pub fn declaration(&self) -> &K {
        &self.issued.declaration
    }

    /// The clock reading the comparison was issued at.
    pub fn opened(&self) -> &BigUint {
        &self.issued.opened
    }

    /// The consumer's payload.
    pub fn payload(&self) -> &D {
        &self.issued.payload
    }

    /// Whether `other` is this very issuance (by identity, never by equal value).
    pub fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.issued, &other.issued)
    }

    /// An identity witness of this issuance, for a value a later operation binds to it.
    pub(crate) fn witness(&self) -> IssuanceWitness<P, C, K, D> {
        IssuanceWitness {
            issued: Arc::clone(&self.issued),
        }
    }
}

/// [definition; agent-inferred, October 11] **A return issued for an issuance** (module header): the
/// issuance it answers, by identity, and the consumer's return payload. It is neither `Clone` nor `Copy`.
#[derive(Debug)]
pub struct IssuanceReturn<P, C, K, D, R> {
    issued: Arc<Issued<P, C, K, D>>,
    payload: R,
}

impl<P, C, K, D, R> IssuanceReturn<P, C, K, D, R> {
    /// Whether this return answers `issuance` (by identity, never by equal value).
    pub fn answers(&self, issuance: &Issuance<P, C, K, D>) -> bool {
        Arc::ptr_eq(&self.issued, &issuance.issued)
    }

    /// The answered issuance's chart.
    pub fn comparison_chart(&self) -> &C {
        &self.issued.chart
    }

    /// The answered issuance's payload.
    pub fn comparison_payload(&self) -> &D {
        &self.issued.payload
    }

    /// The consumer's return payload.
    pub fn payload(&self) -> &R {
        &self.payload
    }
}

impl<P: Provenance, C, K, D, R> IssuanceReturn<P, C, K, D, R> {
    /// Whether `producer` issued the answered comparison on its present law.
    pub fn issued_by(&self, producer: &P) -> bool {
        self.issued.producer.same(producer)
    }
}

/// [definition; agent-inferred, October 11] **An identity witness of an issuance**: held by a value that
/// a later operation binds to the issuance. It confers no authority and only identifies; it is `Clone`
/// so the value holding it may be.
#[derive(Debug)]
pub struct IssuanceWitness<P, C, K, D> {
    issued: Arc<Issued<P, C, K, D>>,
}

impl<P, C, K, D> Clone for IssuanceWitness<P, C, K, D> {
    fn clone(&self) -> Self {
        Self {
            issued: Arc::clone(&self.issued),
        }
    }
}

impl<P, C, K, D> PartialEq for IssuanceWitness<P, C, K, D> {
    /// Witnesses of one issuance are equal; witnesses of two issuances never are, whatever their values.
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.issued, &other.issued)
    }
}

impl<P, C, K, D> Eq for IssuanceWitness<P, C, K, D> {}

impl<P, C, K, D> IssuanceWitness<P, C, K, D> {
    /// The immutable producing payload, for crate-owned consuming consistency checks.
    /// Reading it constructs no issuance, return or publication authority.
    pub(crate) fn payload(&self) -> &D {
        &self.issued.payload
    }

    /// Whether this witnesses `issuance`.
    pub fn witnesses(&self, issuance: &Issuance<P, C, K, D>) -> bool {
        Arc::ptr_eq(&self.issued, &issuance.issued)
    }

    /// The witnessed issuance's chart.
    pub fn chart(&self) -> &C {
        &self.issued.chart
    }

    /// The witnessed issuance's declaration.
    pub fn declaration(&self) -> &K {
        &self.issued.declaration
    }
}

impl<P: Provenance, C, K, D> IssuanceWitness<P, C, K, D> {
    /// Whether `producer` issued the witnessed comparison on its present law.
    pub fn issued_by(&self, producer: &P) -> bool {
        self.issued.producer.same(producer)
    }
}

/// [definition; agent-inferred, October 11] **The common publication check**: refused unless `answered`
/// answers a comparison that `producer` issued on its present law ([`Provenance::same`]), read through
/// `chart`. Each consumer calls it where it publishes, before its own adapter law's checks.
pub fn check_publication<P: Provenance, C: PartialEq, K, D, R>(
    answered: &IssuanceReturn<P, C, K, D, R>,
    producer: &P,
    chart: &C,
) -> Result<(), &'static str> {
    if !answered.issued_by(producer) {
        return Err("the comparison was issued by this producer on its present law");
    }
    if answered.comparison_chart() != chart {
        return Err("the comparison is read through the chart that issued it");
    }
    Ok(())
}

/// [definition; agent-inferred, October 11] **The common publication check for a staged publication**:
/// a consumer that stages its publication at another call carries the issuance's witness into the
/// staging, and is refused unless `producer` issued the witnessed comparison on its present law, read
/// through `chart` (the asynchronous form of [`check_publication`]; the HNN's deposit is its consumer).
pub fn check_witnessed_publication<P: Provenance, C: PartialEq, K, D>(
    witness: &IssuanceWitness<P, C, K, D>,
    producer: &P,
    chart: &C,
) -> Result<(), &'static str> {
    if !witness.issued_by(producer) {
        return Err("the comparison was issued by this producer on its present law");
    }
    if witness.chart() != chart {
        return Err("the comparison is read through the chart that issued it");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A producer whose present law is a shared pointer: two producers are the same exactly when they
    /// share it.
    #[derive(Debug)]
    struct Law(Arc<u32>);

    impl Provenance for Law {
        fn same(&self, other: &Self) -> bool {
            Arc::ptr_eq(&self.0, &other.0)
        }
    }

    /// [implemented-exact; the common issuance] **A return publishes only under the producer that
    /// issued its comparison, read through the issuing chart; identity, never equal value.**
    #[test]
    fn a_return_publishes_only_under_its_issuing_producer_and_chart() {
        let law = Arc::new(7u32);
        let producer = Law(Arc::clone(&law));
        let twin = Law(Arc::new(7u32));
        let a = Issuance::issue(Law(Arc::clone(&law)), 1u8, "declared", BigUint::from(3u8), 11u32);
        let b = Issuance::issue(Law(Arc::clone(&law)), 1u8, "declared", BigUint::from(3u8), 11u32);
        let answered = a.answering(5u32);
        assert!(answered.answers(&a) && !answered.answers(&b), "an equal issuance is another");
        assert_eq!(check_publication(&answered, &producer, &1u8), Ok(()));
        assert!(check_publication(&answered, &twin, &1u8).is_err(), "an equal-valued producer is another");
        assert!(check_publication(&answered, &producer, &2u8).is_err(), "another chart");
        let witness = a.witness();
        assert!(witness.witnesses(&a) && !witness.witnesses(&b));
        assert!(witness == a.witness() && witness != b.witness());
        assert_eq!(check_witnessed_publication(&witness, &producer, &1u8), Ok(()));
        assert!(check_witnessed_publication(&witness, &twin, &1u8).is_err());
        assert!(check_witnessed_publication(&witness, &producer, &2u8).is_err());
    }
}
