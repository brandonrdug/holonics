//! Exact receiving precision candidates enter the existing staged publication law.

use super::*;
use crate::hnn::constitution::coarsening::{
    PreparedPrecisionAction, ReceivingPrecisionActionFamily, ReceivingPrecisionActionReading,
    ReceivingPrecisionProgressObserver,
};
use std::cell::RefCell;

/// The actual selected deposition, or Hold with its complete candidate readings.
/// This return confers no authority; the method recomputes its own candidates.
#[derive(Clone, Debug)]
pub struct ReceivingPrecisionReturn {
    pub action: ReceivingPrecisionActionReading,
    pub publication: Option<DepositReturn>,
}
const HOLD: &str =
    "the certified receiving precision family has no unambiguously priced admitted endpoint";

impl Reference {
    /// One complete original deposition with a certified receiving representation.
    /// Every reached landmark, population and native material step stays in that
    /// candidate. The SAME arrived operand is read at each full successor on a
    /// scratch copy of the original charts, then the common publication owner
    /// repeats and validates the selected read before its sole atomic write.
    ///
    /// First scope: exact unrecorded ordinary Anchor reception. This inherits the
    /// ordinary selector for other material families and certifies R's actual
    /// endpoint; it grants no finite-ray or feedback-codec derivative theorem.
    pub fn deposit_with_receiving_precision(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        comparison: &CompareReturn,
        family: &ReceivingPrecisionActionFamily,
    ) -> Result<ReceivingPrecisionReturn, HnnError> {
        self.deposit_full_precision(resident, staged, comparison, family, None)
    }

    /// The identical complete deposition law with a read-only exterior progress
    /// observer. The callback may report native algebraic work and halving, but
    /// supplies no candidate, target, exponent or publication authority.
    pub fn deposit_with_receiving_precision_observed(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        comparison: &CompareReturn,
        family: &ReceivingPrecisionActionFamily,
        observer: ReceivingPrecisionProgressObserver,
    ) -> Result<ReceivingPrecisionReturn, HnnError> {
        self.deposit_full_precision(resident, staged, comparison, family, Some(observer))
    }

    fn deposit_full_precision(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        comparison: &CompareReturn,
        family: &ReceivingPrecisionActionFamily,
        observer: Option<ReceivingPrecisionProgressObserver>,
    ) -> Result<ReceivingPrecisionReturn, HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(&staged)?;
        let arrived = resident.arrived.as_ref().ok_or(HnnError::Shape {
            what: "the arrived targets a full precision deposit was compared on",
            expected: 1,
            found: 0,
        })?;
        arrived.comparison.binds(staged)?;
        if arrived.recorded.is_some() || arrived.comparison.is_paired() {
            return Err(HnnError::Unadmitted {
                reason: "a full precision candidate prices its own ordinary unrecorded categorical arrival",
            });
        }
        let reread_setup_bits = arrived
            .bits()
            .checked_add(resident.charts.bits())
            .ok_or(HnnError::CountOverflow)?;
        let arrived = arrived.clone();
        let field = resident.field.clone();
        let charts = resident.charts.clone();
        let plan: RefCell<Option<PreparedPrecisionAction>> = RefCell::new(None);
        let result = mutual::PreparedDepositPublication::prepare_with(
            resident,
            staged,
            |theta, deposit, retained, issuer| {
                if deposit != &comparison.deposit {
                    return Err(HnnError::Unadmitted {
                        reason: "full precision consumes every step of the actual retained original comparison",
                    });
                }
                let mut prepared = theta.certified_full_receiving_precision(
                    comparison,
                    family,
                    retained,
                    issuer,
                    reread_setup_bits,
                    |successor| {
                        // Each detached candidate starts from the SAME original
                        // chart cache, exactly as the final common reread does.
                        let mut scratch = charts.clone();
                        arrived.reread_costed(&field, successor, &mut scratch)
                    },
                    observer.clone(),
                )?;
                let successors = prepared.take_successors();
                *plan.borrow_mut() = Some(prepared);
                successors
                    .map(Successors::from_precision)
                    .ok_or(HnnError::Unadmitted { reason: HOLD })
            },
            |theta, actual| {
                plan.borrow().as_ref().ok_or(HnnError::Unadmitted {
                reason: "the complete actual precision reread retains its own certified candidate family",
            })?.validate(theta, actual)
            },
        );
        match result {
            Ok(prepared) => {
                let action = plan.into_inner().expect("formed by common owner").reading;
                Ok(ReceivingPrecisionReturn {
                    action,
                    publication: Some(prepared.commit()),
                })
            }
            Err(HnnError::Unadmitted { reason: HOLD }) => {
                let action = plan
                    .into_inner()
                    .expect("a full candidate Hold has its actual reading")
                    .reading;
                Ok(ReceivingPrecisionReturn {
                    action,
                    publication: None,
                })
            }
            Err(error) => Err(error),
        }
    }

    /// An actually issued receiving comparison, consumed only through its own staged
    /// slot and the common native reread/chart/tally/ledger/commit owner. First scope:
    /// exact unrecorded ordinary Anchor reception; no active J/E or coupled World law.
    pub fn deposit_receiving_precision(
        &self,
        resident: &mut Resident,
        staged: StagedId,
        comparison: &CompareReturn,
        family: &ReceivingPrecisionActionFamily,
    ) -> Result<ReceivingPrecisionReturn, HnnError> {
        resident.admit_exact_current()?;
        let plan: RefCell<Option<PreparedPrecisionAction>> = RefCell::new(None);
        let result = mutual::PreparedDepositPublication::prepare_with(
            resident,
            staged,
            |theta, deposit, retained, issuer| {
                if deposit != &comparison.deposit {
                    return Err(HnnError::Unadmitted {
                        reason: "a precision action consumes the actual retained deposit of its own staged comparison",
                    });
                }
                let mut prepared =
                    theta.certified_receiving_precision(comparison, family, retained, issuer)?;
                let successors = prepared.take_successors();
                *plan.borrow_mut() = Some(prepared);
                successors
                    .map(Successors::from_precision)
                    .ok_or(HnnError::Unadmitted { reason: HOLD })
            },
            |theta, actual| {
                plan.borrow().as_ref().ok_or(HnnError::Unadmitted {
                reason:"an actual precision reread retains its privately certified candidate family",
            })?.validate(theta,actual)
            },
        );
        match result {
            Ok(prepared) => {
                let action = plan.into_inner().expect("formed by common owner").reading;
                Ok(ReceivingPrecisionReturn {
                    action,
                    publication: Some(prepared.commit()),
                })
            }
            Err(HnnError::Unadmitted { reason: HOLD }) => {
                let action = plan
                    .into_inner()
                    .expect("a candidate Hold has its actual family reading")
                    .reading;
                Ok(ReceivingPrecisionReturn {
                    action,
                    publication: None,
                })
            }
            Err(error) => Err(error),
        }
    }
}
