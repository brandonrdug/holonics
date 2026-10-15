//! Fixed receiving precision cells priced on an actual reached comparison.
//!
//! [agent-inferred] A code-mass `W` is a likelihood, not a native map. This owner
//! first executes the existing complete receiving-only deposition candidate, then
//! measures a predeclared finite family of native map representations. For a fixed
//! cell q, `W_c + r_c = W_native + r_native` entry by entry. No mode is deleted and
//! no residual is released. Exact residual storage may cost more than it saves.
//!
//! This is a read-only measurement: neither its neighbor ray reading nor its price
//! is publication authority. A nonzero extra map displacement needs a new consuming
//! argument in the actual deposition certificate and map/Gram lattice owner. The
//! existing ordinary certificate cannot be attached to the changed endpoint.

use super::*;
use crate::hnn::port::CompareReturn;
use crate::hnn::ratio::{Face,Faces,HolonRatio,TargetPhases};
use crate::hnn::receiving::ReceivingRead;
use crate::ratio::algebraic::interval_sum;

mod action;
pub use action::{ReceivingPrecisionActionFamily,ReceivingPrecisionActionReading,
    ReceivingPrecisionActionCandidate,ReceivingPrecisionActionRefusal,
    ReceivingPrecisionProgress,ReceivingPrecisionProgressObserver};
pub(crate) use action::CertifiedPrecisionSuccessors;
pub(crate) use action::PreparedPrecisionAction;
pub(super) use action::FullPrecisionEndpoint;
pub(super) use action::FIXED_TAIL;
pub(super) use action::{adaptive_map, adaptive_map_at, excursion_levels, start_native_map, AdaptiveMap};
pub(super) use action::{MapCodec,deposit_map,deposit_map_releasing,deposit_map_parts,map_on_lattice,write_map_codec,read_map_codec,
    admit_restored_map_codec,admit_standard_deposit};

fn refuse<T>(reason:&'static str)->Result<T,HnnError> {Err(HnnError::Unadmitted {reason})}
fn add(total:&mut u64,part:u64)->Result<(),HnnError> {
    *total=total.checked_add(part).ok_or(HnnError::CountOverflow)?;Ok(())
}
pub(super) fn natural(n:usize)->u64 {u64::from(usize::BITS-n.leading_zeros()).max(1)}
fn gamma_bits(bits:u64)->Result<u64,HnnError> {
    bits.checked_mul(2).and_then(|n|n.checked_sub(1)).ok_or(HnnError::CountOverflow)
}
fn rational_code(x:&Rat)->Result<u64,HnnError> {
    // Sign, gamma(|numerator|+1), gamma(positive denominator): a self-delimiting
    // exact rational code. It is distinct from the code length of the reached face.
    let numerator=x.numer().abs()+BigInt::one();
    let mut n=1;add(&mut n,gamma_bits(numerator.bits())?)?;
    add(&mut n,gamma_bits(x.denom().bits())?)?;Ok(n)
}
fn matrix_difference(a:&ExactRatMatrix,b:&ExactRatMatrix)->Result<ExactRatMatrix,HnnError> {
    if (a.rows(),a.columns())!=(b.rows(),b.columns()) {
        return refuse("a precision neighbor preserves the complete raw map shape");
    }
    flat_matrix(a.rows(),a.columns(),a.entries().iter().zip(b.entries()).map(|(a,b)|a-b).collect())
}

/// A fixed family member; Native retains the actual ordinary successor exactly.
/// Fixed changes only the proposed map's representation, at a declared raw map cell.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum ReceivingPrecisionCell {Native,Fixed(Lattice)}

/// A finite receiver-relative declaration, fixed before the candidate measurement.
/// The box only bounds features that actually lie in it; it is not a trajectory,
/// amplitude, storage or indefinite future bound. Margins are separate code/phase faces.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionFamily {
    ring:usize,grain:u64,cells:Vec<ReceivingPrecisionCell>,feature_box:Vec<Rat>,
    code_margin:Rat,phase_margin:Rat,budget:ReceivingPrecisionScanBudget,
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionScanBudget {pub cells:usize,pub row_products:usize,pub bits:u64}
impl ReceivingPrecisionFamily {
    pub fn declare(ring:usize,grain:u64,cells:Vec<ReceivingPrecisionCell>,feature_box:Vec<Rat>,
        code_margin:Rat,phase_margin:Rat,budget:ReceivingPrecisionScanBudget)->Result<Self,HnnError> {
        if grain==0 || cells.is_empty() || !cells.contains(&ReceivingPrecisionCell::Native)
            || cells.len()>budget.cells || feature_box.is_empty()
            || feature_box.iter().any(Signed::is_negative)
            || code_margin.is_negative() || phase_margin.is_negative()
            || cells.iter().enumerate().any(|(i,c)|cells[..i].contains(c)) {
            return refuse("a receiving precision family has unique fixed cells, Native, nonnegative margins and a finite feature box");
        }
        if cells.iter().any(|c|matches!(c,ReceivingPrecisionCell::Fixed(l) if u64::from(l.exponent())>budget.bits)) {
            return refuse("a fixed precision mesh is admitted before constructing its exact denominator");
        }
        Ok(Self {ring,grain,cells,feature_box,code_margin,phase_margin,budget})
    }
    pub fn cells(&self)->&[ReceivingPrecisionCell] {&self.cells}
    pub fn feature_box(&self)->&[Rat] {&self.feature_box}
}

/// The exact cell counts and contemporary carry. This contains no normal statistics,
/// issue, predecessor history or published material. Decoding the center is explicit.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionImage {
    rows:usize,columns:usize,mesh:Lattice,counts:Vec<BigInt>,carry:Vec<Rat>,
}
impl ReceivingPrecisionImage {
    pub fn mesh(&self)->Lattice {self.mesh}
    pub fn counts(&self)->&[BigInt] {&self.counts}
    pub fn carry(&self)->&[Rat] {&self.carry}
    pub fn decode_map(&self)->Result<ExactRatMatrix,HnnError> {
        flat_matrix(self.rows,self.columns,self.counts.iter()
            .map(|n|Rat::new(n.clone(),self.mesh.scale())).collect())
    }
    pub fn decode_total(&self)->Result<ExactRatMatrix,HnnError> {
        flat_matrix(self.rows,self.columns,self.counts.iter().zip(&self.carry)
            .map(|(n,r)|Rat::new(n.clone(),self.mesh.scale())+r).collect())
    }
    pub fn stored_bits(&self)->Result<u64,HnnError> {
        let mut total=natural(self.rows)+natural(self.columns)+natural(self.mesh.exponent() as usize);
        for count in &self.counts {add(&mut total,count.bits().checked_add(1).ok_or(HnnError::CountOverflow)?)?;}
        // The current image stores a dense carry vector. Zero ratios and its full
        // coordinate extent are present too; its prefix codec below may omit zeros.
        add(&mut total,natural(self.carry.len()))?;
        for r in &self.carry {add(&mut total,bits(r))?;}
        Ok(total)
    }
    pub fn description_bits(&self)->Result<u64,HnnError> {
        let mut total=gamma_bits(natural(self.rows+1))?;
        add(&mut total,gamma_bits(natural(self.columns+1))?)?;
        add(&mut total,gamma_bits(natural(self.mesh.exponent() as usize+1))?)?;
        for n in &self.counts {
            add(&mut total,1)?;add(&mut total,gamma_bits((n.abs()+BigInt::one()).bits())?)?;
        }
        add(&mut total,gamma_bits(natural(self.carry.iter().filter(|r|!r.is_zero()).count()+1))?)?;
        for (i,r) in self.carry.iter().enumerate().filter(|(_,r)|!r.is_zero()) {
            add(&mut total,gamma_bits(natural(i+1))?)?;add(&mut total,rational_code(r)?)?;
        }
        Ok(total)
    }
}

/// Every station's actual reached pairing is retained as a series, including zero rows.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionPairing {
    pub station:usize,pub native:Rat,pub neighbor:Rat,pub precision_change:Rat,
    pub native_logits:Vec<Rat>,pub neighbor_logits:Vec<Rat>,pub phase_displacement:Vec<Rat>,
}
/// An audit of the actual endpoint's original-producer ray, not a deposited certificate.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionRay {
    pub alignment:Rat,pub odometer_defect:Rat,pub lower_alignment:Rat,
    pub curvature_upper:Rat,pub oscillation:Rat,pub passes_unit_ray_bounds:bool,
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum ReceivingPrecisionDisposition {
    /// The map endpoint is exactly the existing native successor; no new map action.
    OrdinaryNativeCandidate,
    /// Its price cannot certify a changed native endpoint or the next carried law.
    NeedsActualCandidateCertificate,
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionCandidate {
    pub cell:ReceivingPrecisionCell,pub image:ReceivingPrecisionImage,
    pub delta:ExactRatMatrix,pub precision_delta:ExactRatMatrix,
    pub pairings:Vec<ReceivingPrecisionPairing>,pub ray:ReceivingPrecisionRay,
    pub code:ExactInterval,pub phase:Rat,pub complete_price:ExactInterval,
    pub description_bits:u64,pub native_map_and_carry_bits:u64,
    pub proposed_map_and_carry_bits:u64,pub native_normal_law_bits:u64,
    pub proposed_normal_law_payload_bits:u64,pub finite_box_logits:Vec<Rat>,
    pub within_pinned_margins:bool,pub disposition:ReceivingPrecisionDisposition,
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum ReceivingPrecisionSelection {
    /// This selects only the unchanged ordinary native endpoint, never a new precision action.
    Ordinary {candidate:usize},
    /// A measured neighbor is lower in price, but cannot be published without the consuming join.
    NeedsActualCandidateCertificate {candidate:usize},
    /// Margins fail or the price/phase intervals cannot order the admissible family.
    Hold,
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionWork {
    pub native_successors:usize,pub entries_split:usize,pub row_products:usize,
    pub pairing_products:usize,pub face_reads:usize,pub payload_bits: u64,pub arithmetic_peak_bits:u64,
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionScan {
    pub commit:u64,pub ring:usize,pub native:DepositReading,
    pub before_code:ExactInterval,pub before_phase:Rat,pub before_description_bits:u64,
    pub candidates:Vec<ReceivingPrecisionCandidate>,pub selection:ReceivingPrecisionSelection,
    pub work:ReceivingPrecisionWork,
}

/// Re-represent the exact contemporary map+carry; no approximation of its reconstructed value.
fn encode(law:&NormalLaw,cell:ReceivingPrecisionCell,native_mesh:Lattice)
    ->Result<(ReceivingPrecisionImage,u64),HnnError> {
    let mesh=match cell {ReceivingPrecisionCell::Native=>native_mesh,ReceivingPrecisionCell::Fixed(l)=>l};
    let old=law.map_remainder();
    if (old.rows(),old.columns())!=(law.map.rows(),law.map.columns()) {
        return refuse("a native receiving map and its carry have the same complete dimensions");
    }
    let mut counts=Vec::with_capacity(law.map.entries().len());
    let mut carry=Vec::with_capacity(law.map.entries().len());let mut peak=0;
    for (w,r) in law.map.entries().iter().zip(old.entries()) {
        let total=w+r;
        let (n,rest)=match cell {
            ReceivingPrecisionCell::Native=>{
                let coordinate=w*Rat::from_integer(mesh.scale());
                if !coordinate.is_integer() {return refuse("the Native precision member keeps the actual map lattice");}
                (coordinate.to_integer(),r.clone())
            },
            ReceivingPrecisionCell::Fixed(_)=>mesh.div_rem(&total),
        };
        if Rat::new(n.clone(),mesh.scale())+&rest!=total {
            return refuse("a precision image retains the exact map plus contemporary carry");
        }
        // Wide division products, quotient, decoded center, retained residual and total
        // coexist during this entry. This is an exact arithmetic work reading, not RSS.
        let scaled=total.numer()<<mesh.exponent() as usize;
        let center=Rat::new(n.clone(),mesh.scale());
        let mut simultaneous=scaled.bits()+1;
        for x in [&total,&center,&rest,w,r] {add(&mut simultaneous,bits(x))?;}
        add(&mut simultaneous,n.bits()+1)?;peak=peak.max(simultaneous);
        counts.push(n);carry.push(rest);
    }
    Ok((ReceivingPrecisionImage {rows:law.map.rows(),columns:law.map.columns(),mesh,counts,carry},peak))
}
fn ratio_at(original:&HolonRatio,logits:Vec<Vec<Rat>>,grain:u64)->Result<HolonRatio,HnnError> {
    let n=original.faces().faces.len();
    if logits.len()!=n || original.phases().len()!=original.stations().len() {return refuse("precision prices keep the actual compared station partition");}
    let reads=logits.into_iter().map(|x|ReceivingRead::of_logits(x,grain)).collect::<Vec<_>>();
    let mut targets=vec![0;n];let mut phases=vec![Rat::zero();n];let mut compared=vec![false;n];
    let branch=original.phases().first().map(|p|p.branch.clone()).ok_or(HnnError::Unadmitted {
        reason:"a precision scan consumes at least one actual comparison",
    })?;
    for (&station,phase) in original.stations().iter().zip(original.phases()) {
        if station>=n || phase.branch!=branch {return refuse("precision pricing keeps each actual station and common winding branch");}
        targets[station]=phase.target;phases[station]=phase.target_phase.clone();compared[station]=true;
    }
    HolonRatio::compare_partition(Faces::of_reads(&reads,grain)?,&targets,&TargetPhases {branch,phases},&compared)
}

impl Constitution {
    /// Measure fixed raw map cells on a genuine reached categorical comparison. No result
    /// issues a candidate, mutates Theta or bypasses the existing Resident's publication.
    /// The actual comparison's other families remain outside this receiving-only scan.
    pub fn receiving_precision_scan(&self,comparison:&CompareReturn,family:&ReceivingPrecisionFamily)
        ->Result<ReceivingPrecisionScan,HnnError> {
        let deposit=&comparison.deposit;self.admit_producer(deposit)?;
        let witness=deposit.comparison_witness().ok_or(HnnError::Unadmitted {
            reason:"a precision scan consumes an actually issued comparison",
        })?;
        if deposit.requested_for().is_none() || deposit.cut().is_none()
            || !witness.issued_by(&crate::hnn::reference::ComparisonProvenance {
                occurrence:deposit.cut(),commit:self.commit,
            }) || deposit.contact_candidate_scope().is_some() || !deposit.joint_uncertainties().is_empty() {
            return refuse("this receiving-only precision scan keeps actual issuer/request/producer and excludes recorded conditional or uncertain contact scopes");
        }
        // Public CompareReturn fields are readings, not substitutes for the
        // immutable issued raw face and full target/frame/request used to price it.
        witness.payload().admit_receiving_precision_return(comparison)?;
        let locus=Locus::ReceivingMap(family.ring);
        let law=self.receiving_law(family.ring).ok_or(HnnError::MissingReceivingMap {ring:family.ring})?;
        let linear=deposit.linear().iter().filter(|s|s.locus==LinearLocus::Receiving(family.ring)).collect::<Vec<_>>();
        if linear.len()!=1 {return refuse("a precision scan has one actual reached receiving-map step");}
        let step=linear[0];let samples=&step.samples;
        let faces=comparison.forward.faces();let covector=comparison.forward.covector()?;
        let n=law.map.columns();let m=law.map.rows();
        if m==0 || m%2!=0 || n==0 || family.feature_box.len()!=n || samples.len()!=faces.faces.len()
            || faces.logits.len()!=samples.len() || covector.logits().len()!=samples.len()
            || comparison.phases.is_empty() || comparison.phases.iter().any(|p|p.ring()!=family.ring||p.grain()!=family.grain)
            || faces.faces.iter().any(|f|f.grain()!=family.grain||f.cells().len()*2!=m) {
            return refuse("a precision family keeps the complete actual receiver, grain, raw dimensions and stations");
        }
        for (t,sample) in samples.iter().enumerate() {
            if sample.feature.len()!=n || sample.covector.len()!=m || faces.logits[t].len()!=m
                || sample.weight!=Rat::one() || sample.covector!=covector.descent(t)
                || sample.feature.iter().zip(&family.feature_box).any(|(f,b)|f.abs()>*b)
                || Face::of_read(&ReceivingRead::of_logits(faces.logits[t].clone(),family.grain),family.grain)?!=faces.faces[t] {
                return refuse("a precision scan reads the same actual reached features/covector/face and admitted feature box");
            }
        }
        // Native endpoint read AND neighbor read at every reached sample, plus the
        // fixed input-box bound per row. No repeated native matrix application is free.
        let entries=m.checked_mul(n).ok_or(HnnError::CountOverflow)?;
        let products=samples.len().checked_mul(2).and_then(|p|p.checked_add(1))
            .and_then(|p|p.checked_mul(entries)).and_then(|p|p.checked_mul(family.cells.len()))
            .ok_or(HnnError::CountOverflow)?;
        let pairing_products=samples.len().checked_mul(2).and_then(|p|p.checked_mul(m))
            .and_then(|p|p.checked_mul(family.cells.len())).ok_or(HnnError::CountOverflow)?;
        if products>family.budget.row_products {return refuse("the fixed receiving precision scan exceeds its predeclared row-product work");}
        // SAME producer/cut/request/comparison; keep its exact receiving step and Reach.
        // This is an explicit receiving-only part, not a fabricated gradient or eta.
        let mut part=deposit.part(vec![step.clone()],Vec::new(),vec![locus]);
        if let Some(reach)=deposit.reach() {part=part.with_reach(reach.clone());}
        let (native,native_read)=self.deposited(&part)?;
        let next=native.receiving_law(family.ring).ok_or(HnnError::MissingReceivingMap {ring:family.ring})?;
        let native_mesh=native.lattice(locus)?;
        let native_delta=matrix_difference(next.map(),law.map())?;
        let (before_image,_)=encode(law,ReceivingPrecisionCell::Native,self.lattice(locus)?)?;
        let before_description=before_image.description_bits()?;
        let before_code=comparison.forward.code_length()?;let before_phase=comparison.forward.excess();
        let before_price=interval_sum(&before_code,&ExactInterval::point(Rat::from_integer(BigInt::from(before_description))))?;
        let mut native_map_bits=next.map_carry.bits();
        for value in next.map.entries() {add(&mut native_map_bits,bits(value))?;}
        let native_normal_bits=next.carrier_bits().total();
        // Old and detached native constitutions, the exact reached return, pinned
        // descriptor, baseline image/code and output candidates coexist in the scan.
        // This is a conservative logical-bit charge, not a whole-heap byte bound.
        let mut payload=self.exact_bits();add(&mut payload,native.exact_bits())?;
        add(&mut payload,comparison.deposit.bits())?;add(&mut payload,before_image.stored_bits()?)?;
        for value in family.feature_box.iter().chain([&family.code_margin,&family.phase_margin]) {add(&mut payload,bits(value))?;}
        for value in [&before_code.lower,&before_code.upper,&before_phase] {add(&mut payload,bits(value))?;}
        if payload>family.budget.bits {return refuse("the actual native precursor and declared precision workspace exceed the scan budget");}
        let mut candidates=Vec::with_capacity(family.cells.len());let mut arithmetic_peak=0;
        for (index,&cell) in family.cells.iter().enumerate() {
            let (image,peak)=encode(next,cell,native_mesh)?;arithmetic_peak=arithmetic_peak.max(peak);
            let center=image.decode_map()?;
            let delta=matrix_difference(&center,law.map())?;let extra=matrix_difference(&center,next.map())?;
            let mut logits=faces.logits.clone();let mut pairings=Vec::with_capacity(samples.len());
            for (station,sample) in samples.iter().enumerate() {
                let native_move=native_delta.apply(&sample.feature)?;let move_c=delta.apply(&sample.feature)?;
                let pairing=|v:&[Rat]|->Rat {sample.covector.iter().zip(v).map(|(g,x)|g*x).sum()};
                let a=pairing(&native_move);let b=pairing(&move_c);
                for (at,change) in logits[station].iter_mut().zip(&move_c) {*at+=change;}
                pairings.push(ReceivingPrecisionPairing {station,native:a.clone(),neighbor:b.clone(),precision_change:b-a,
                    native_logits:native_move,phase_displacement:move_c.iter().skip(1).step_by(2).map(|x|x/rat(2,1)).collect(),neighbor_logits:move_c});
            }
            let ratio=ratio_at(&comparison.forward,logits,family.grain)?;
            let code=ratio.code_length()?;let phase=ratio.excess();
            let mut description=image.description_bits()?;
            // The predeclared family choice is gamma(index+1), distinct from value precision.
            add(&mut description,gamma_bits(natural(index+1))?)?;
            let price=interval_sum(&code,&ExactInterval::point(Rat::from_integer(BigInt::from(description))))?;
            let (moves,osc,alignment)=receiving_fisher_face(samples,&delta.to_rows()).ok_or(HnnError::Unadmitted {
                reason:"the actual precision endpoint has its reached receiving masses",
            })?;
            let defect=odometer_alignment_defect(samples,&delta.to_rows()).ok_or(HnnError::Unadmitted {
                reason:"the actual precision endpoint has its odometer defect",
            })?;
            let lower=&alignment-&defect;let curvature=&moves/rat(2,1);
            let passes=lower.is_positive()&&curvature<=lower&&osc<=Rat::one();
            let finite_box=(0..m).map(|row|(0..n).map(|column|extra.get(row,column).expect("shape")
                .abs()*&family.feature_box[column]).sum()).collect::<Vec<Rat>>();
            let payload_bits=image.stored_bits()?;add(&mut payload,payload_bits)?;
            let proposed_normal_bits=native_normal_bits.checked_sub(native_map_bits)
                .and_then(|b|b.checked_add(payload_bits)).ok_or(HnnError::CountOverflow)?;
            for value in [&alignment,&defect,&lower,&curvature,&osc,&code.lower,&code.upper,
                &phase,&price.lower,&price.upper] {add(&mut payload,bits(value))?;}
            for value in &finite_box {add(&mut payload,bits(value))?;}
            // Actual payload, decoded center/delta/extra and station vectors coexist in scan.
            for matrix in [&center,&delta,&extra] {for value in matrix.entries() {add(&mut payload,bits(value))?;}}
            for p in &pairings {for x in p.native_logits.iter().chain(&p.neighbor_logits).chain(&p.phase_displacement) {add(&mut payload,bits(x))?;}}
            if payload.checked_add(arithmetic_peak).is_none_or(|b|b>family.budget.bits) {
                return refuse("the exact precision payload and arithmetic exceed the predeclared bit workspace");
            }
            let disposition=if extra.entries().iter().all(Zero::is_zero) {
                ReceivingPrecisionDisposition::OrdinaryNativeCandidate
            } else {ReceivingPrecisionDisposition::NeedsActualCandidateCertificate};
            let within=price.upper<=&before_price.lower+&family.code_margin&&phase<=&before_phase+&family.phase_margin;
            candidates.push(ReceivingPrecisionCandidate {cell,image,delta,precision_delta:extra,pairings,
                ray:ReceivingPrecisionRay {alignment,odometer_defect:defect,lower_alignment:lower,
                    curvature_upper:curvature,oscillation:osc,passes_unit_ray_bounds:passes},
                code,phase,complete_price:price,description_bits:description,native_map_and_carry_bits:native_map_bits,
                proposed_map_and_carry_bits:payload_bits,native_normal_law_bits:native_normal_bits,
                proposed_normal_law_payload_bits:proposed_normal_bits,finite_box_logits:finite_box,
                within_pinned_margins:within,disposition});
        }
        // A unique candidate must dominate every other admissible candidate in BOTH
        // declared price faces. Unresolved ordering is Hold, never positivity-driven grain.
        let allowed=candidates.iter().enumerate().filter(|(_,c)|c.within_pinned_margins).map(|(i,_)|i).collect::<Vec<_>>();
        let winner=allowed.iter().copied().find(|&i|allowed.iter().all(|&j|i==j||
            (candidates[i].complete_price.upper<candidates[j].complete_price.lower&&candidates[i].phase<=candidates[j].phase)));
        let selection=match winner {
            Some(candidate)=>match candidates[candidate].disposition {
                ReceivingPrecisionDisposition::OrdinaryNativeCandidate=>ReceivingPrecisionSelection::Ordinary {candidate},
                ReceivingPrecisionDisposition::NeedsActualCandidateCertificate=>ReceivingPrecisionSelection::NeedsActualCandidateCertificate {candidate},
            },None=>ReceivingPrecisionSelection::Hold,
        };
        Ok(ReceivingPrecisionScan {commit:self.commit,ring:family.ring,native:native_read,
            before_code,before_phase,before_description_bits:before_description,candidates,selection,
            work:ReceivingPrecisionWork {native_successors:1,
                entries_split:entries.checked_mul(family.cells.len()).ok_or(HnnError::CountOverflow)?,row_products:products,
                pairing_products,face_reads:samples.len().checked_mul(family.cells.len()).ok_or(HnnError::CountOverflow)?,
                payload_bits:payload,arithmetic_peak_bits:arithmetic_peak}})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_fixed_cells_keep_exact_lattice_ties_and_nonzero_carry_without_release() {
        let map=ExactRatMatrix::shaped(2,4,vec![vec![rat(-1,1),rat(-1,2),rat(1,2),rat(1,1)],
            vec![rat(-3,2),rat(3,2),rat(-1,3),rat(1,3)]]).unwrap();
        let law=NormalLaw::with_prior(map.clone());
        let (image,peak)=encode(&law,ReceivingPrecisionCell::Fixed(Lattice::new(0)),Lattice::new(8)).unwrap();
        assert_eq!(image.counts(),&[BigInt::from(-1),BigInt::from(0),BigInt::from(1),BigInt::from(1),
            BigInt::from(-1),BigInt::from(2),BigInt::from(0),BigInt::from(0)]);
        assert_eq!(image.decode_total().unwrap(),map);
        assert!(image.carry().iter().all(|r|r>=&rat(-1,2)&&r<&rat(1,2)));
        assert!(peak>0);assert!(image.carry().iter().any(|r|!r.is_zero()));
        assert!(image.description_bits().unwrap()>0);assert!(image.stored_bits().unwrap()>0);
        let mut carried=law.clone();carried.map_carry.0.insert(7,rat(1,11));
        let (image,_)=encode(&carried,ReceivingPrecisionCell::Fixed(Lattice::new(2)),Lattice::new(8)).unwrap();
        let total=carried.map().get(1,3).unwrap()+rat(1,11);
        assert_eq!(image.decode_total().unwrap().get(1,3).unwrap(),&total);
    }
    #[test]
    fn exact_residual_price_can_exceed_the_raw_map_saving() {
        let law=NormalLaw::with_prior(ExactRatMatrix::shaped(2,2,vec![vec![rat(1,32749),rat(-1,32719)],
            vec![rat(-1,32717),rat(1,32713)]]).unwrap());
        let (image,_)=encode(&law,ReceivingPrecisionCell::Fixed(Lattice::new(0)),Lattice::new(8)).unwrap();
        assert!(image.counts().iter().all(Zero::is_zero));
        assert_eq!(image.decode_total().unwrap(),*law.map());
        let raw=law.map().entries().iter().map(bits).sum::<u64>();
        assert!(image.stored_bits().unwrap()>raw,"exact residuals plus counts and metadata defeat an entries-only saving");
        assert!(image.description_bits().unwrap()>raw);
    }
}
