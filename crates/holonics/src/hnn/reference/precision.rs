//! Exact receiving precision candidates enter the existing staged publication law.

use super::*;
use crate::hnn::constitution::coarsening::{ReceivingPrecisionActionFamily,
    ReceivingPrecisionActionReading,PreparedPrecisionAction};
use std::cell::RefCell;

/// The actual selected deposition, or Hold with its complete candidate readings.
/// This return confers no authority; the method recomputes its own candidates.
#[derive(Clone,Debug)]
pub struct ReceivingPrecisionReturn {
    pub action:ReceivingPrecisionActionReading,
    pub publication:Option<DepositReturn>,
}
const HOLD:&str="the certified receiving precision family has no unambiguously priced admitted endpoint";

impl Reference {
    /// An actually issued receiving comparison, consumed only through its own staged
    /// slot and the common native reread/chart/tally/ledger/commit owner. First scope:
    /// exact unrecorded ordinary Anchor reception; no active J/E or coupled World law.
    pub fn deposit_receiving_precision(&self,resident:&mut Resident,staged:StagedId,
        comparison:&CompareReturn,family:&ReceivingPrecisionActionFamily)->Result<ReceivingPrecisionReturn,HnnError> {
        resident.admit_exact_current()?;
        let plan:RefCell<Option<PreparedPrecisionAction>>=RefCell::new(None);
        let result=mutual::PreparedDepositPublication::prepare_with(resident,staged,
            |theta,deposit,retained,issuer| {
                if deposit!=&comparison.deposit {return Err(HnnError::Unadmitted {
                    reason:"a precision action consumes the actual retained deposit of its own staged comparison",
                });}
                let mut prepared=theta.certified_receiving_precision(comparison,family,retained,issuer)?;
                let successors=prepared.take_successors();*plan.borrow_mut()=Some(prepared);
                successors.map(Successors::from_precision).ok_or(HnnError::Unadmitted {reason:HOLD})
            },|theta,actual|plan.borrow().as_ref().ok_or(HnnError::Unadmitted {
                reason:"an actual precision reread retains its privately certified candidate family",
            })?.validate(theta,actual));
        match result {
            Ok(prepared)=>{
                let action=plan.into_inner().expect("formed by common owner").reading;
                Ok(ReceivingPrecisionReturn {action,publication:Some(prepared.commit())})
            }
            Err(HnnError::Unadmitted {reason:HOLD})=>{
                let action=plan.into_inner().expect("a candidate Hold has its actual family reading").reading;
                Ok(ReceivingPrecisionReturn {action,publication:None})
            }
            Err(error)=>Err(error),
        }
    }
}
