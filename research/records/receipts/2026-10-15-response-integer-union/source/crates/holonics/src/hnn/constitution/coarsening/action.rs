//! A separately framed exact receiving Map carry and its actual endpoint certificate.
//! Gram, chart and located-pair units remain the locus's. No codec derivative is used.

use super::*;
use crate::hnn::port::Issuer;
use crate::ratio::integer;

mod full;
mod adaptive;
pub(in crate::hnn::constitution) use adaptive::{adaptive_map, adaptive_map_at, excursion_levels, start_native_map, AdaptiveMap};
pub(in crate::hnn::constitution) use full::FullPrecisionEndpoint;
pub(in crate::hnn::constitution) use full::FIXED_TAIL;

/// Private numerical descriptor: a certified complete endpoint installs it, or an actual
/// local response admits the unchanged native point's current mesh before its first Map
/// stroke. It cannot issue a comparison or restore a previously released residual.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(in crate::hnn::constitution) struct MapCodec {
    mesh:Lattice,grain:u64,rows:usize,columns:usize,
}
impl MapCodec {
    pub(in crate::hnn::constitution) fn bits(self)->u64 {
        1+natural(self.mesh.exponent() as usize)+natural(self.rows)+natural(self.columns)
            +u64::from(u64::BITS-self.grain.leading_zeros()).max(1)
    }
    pub(in crate::hnn::constitution) fn mesh(self)->Lattice {self.mesh}
    fn admits(self,law:&NormalLaw)->bool {
        let half=self.mesh.unit()/integer(2);
        self.grain>0 && self.rows>0 && self.rows%2==0 && self.columns>0
            && (self.rows,self.columns)==(law.map.rows(),law.map.columns())
            && law.phase.is_some() && law.located.is_some() && law.symmetry.is_none()
            && law.carrier==crate::hnn::receiving::ReceivingCarrier::Anchor
            && law.map.entries().iter().all(|x|self.mesh.contains(x))
            && law.map_carry.0.iter().all(|(&i,r)|i<law.map.entries().len()&&r>=&(-&half)&&r<&half)
    }
}

/// Exact contemporary carry at the map's OWN mesh. Prox and prior use this same
/// owner and same deposit clock. Existing default maps use the original law.
pub(in crate::hnn::constitution) fn deposit_map(carry:&mut Carry,at:&mut BudgetedCarry,
    codec:Option<MapCodec>,entries:&mut [Rat],updates:&[Rat])->Result<(),HnnError> {
    deposit_map_releasing(carry,at,codec,false,entries,updates)
}

/// The declared bounded mode uses the SAME fine/coarse carry law at its OWN Map mesh.
/// Exact mode remains available as a distinct declared representation.
pub(in crate::hnn::constitution) fn deposit_map_releasing(carry:&mut Carry,at:&mut BudgetedCarry,
    codec:Option<MapCodec>,release:bool,entries:&mut [Rat],updates:&[Rat])->Result<(),HnnError> {
    let Some(codec)=codec else {
        if release {return refuse("bounded receiving release has an installed Map decoder");}
        carry.deposit_all(at,Carrier::Map,entries,updates);return Ok(());
    };
    let extent=codec.rows.checked_mul(codec.columns).ok_or(HnnError::CountOverflow)?;
    let half=codec.mesh.unit()/integer(2);
    if entries.len()!=extent || updates.len()!=extent
        || entries.iter().any(|x|!codec.mesh.contains(x))
        || carry.0.iter().any(|(&i,r)|i>=extent||r<&(-&half)||r>=&half)
        || at.staged.iter().any(|((carrier,i),(e,_))|*carrier==Carrier::Map&&(*i>=extent||(!release&&!e.is_zero()))) {
        return refuse("an exact receiving Map update keeps its own complete mesh/carry and same-mode staged coordinates");
    }
    if release {
        codec.mesh.finer(at.precision()).ok_or(HnnError::CountOverflow)?;
        carry.deposit_all_on(at,codec.mesh,Carrier::Map,entries,updates);
        return Ok(());
    }
    // All admissions precede writes. A zero update preserves the exact current
    // remainder, as the existing carry law does; no zero-mode deletion occurs.
    for (index,(entry,update)) in entries.iter_mut().zip(updates).enumerate() {
        if update.is_zero() {continue;}
        let previous=carry.0.remove(&index).unwrap_or_else(Rat::zero);
        let prior=at.staged.remove(&(Carrier::Map,index)).map_or_else(BigInt::zero,|(_,q)|q);
        // Both operands are canonical: native arithmetic produced update,
        // and this carrier's integer split (or cold parser) produced previous.
        // Cancel only their shared denominator factor before the exact split.
        let carried = crate::ratio::add_canonical(update, &previous);
        let (q,remainder)=codec.mesh.div_rem(&carried);
        *entry+=Rat::new(q.clone(),codec.mesh.scale());
        if !remainder.is_zero() {carry.0.insert(index,remainder);}
        at.staged.insert((Carrier::Map,index),(Rat::zero(),prior+q));at.moved=true;
    }
    Ok(())
}

/// The same admitted Map update from an existing integral direction and rate.
/// No exact product is first reduced to Rat merely to be divided at the native cell.
pub(in crate::hnn::constitution) fn deposit_map_parts(carry:&mut Carry,at:&mut BudgetedCarry,
    codec:Option<MapCodec>,release:bool,entries:&mut [Rat],update:&Chart)->Result<(),HnnError> {
    if !update.1.is_positive() || update.0.len()!=entries.len() {
        return refuse("an integral Map update has its complete shape and positive decoder");
    }
    let Some(codec)=codec else {
        if release {return refuse("bounded receiving release has an installed Map decoder");}
        carry.deposit_map_parts(at,at.lattice,false,entries,update);return Ok(());
    };
    let extent=codec.rows.checked_mul(codec.columns).ok_or(HnnError::CountOverflow)?;
    let half=codec.mesh.unit()/integer(2);
    if entries.len()!=extent || entries.iter().any(|x|!codec.mesh.contains(x))
        || carry.0.iter().any(|(&i,r)|i>=extent||r<&(-&half)||r>=&half)
        || at.staged.iter().any(|((carrier,i),(e,_))|*carrier==Carrier::Map&&(*i>=extent||(!release&&!e.is_zero()))) {
        return refuse("an exact receiving Map update keeps its own complete mesh/carry and same-mode staged coordinates");
    }
    if release {codec.mesh.finer(at.precision()).ok_or(HnnError::CountOverflow)?;}
    carry.deposit_map_parts(at,codec.mesh,!release,entries,update);
    Ok(())
}

#[cfg(test)]
mod direct_response_tests {
    use super::*;

    fn pair(carry:&Carry,at:&BudgetedCarry,map:&[Rat],codec:Option<MapCodec>,release:bool,parts:&Chart) {
        let (mut old_c,mut old_a,mut old_map)=(carry.clone(),at.clone(),map.to_vec());
        let updates:Vec<_>=parts.0.iter().map(|n|Rat::new(n.clone(),parts.1.clone())).collect();
        let old=deposit_map_releasing(&mut old_c,&mut old_a,codec,release,&mut old_map,&updates);
        let (mut new_c,mut new_a,mut new_map)=(carry.clone(),at.clone(),map.to_vec());
        let new=deposit_map_parts(&mut new_c,&mut new_a,codec,release,&mut new_map,parts);
        assert_eq!(old.is_ok(),new.is_ok());
        assert_eq!((&old_c,&old_a,&old_map),(&new_c,&new_a,&new_map));
        for (a,b) in old_map.iter().zip(&new_map)
            .chain(old_c.0.values().zip(new_c.0.values()))
            .chain(old_a.staged.values().map(|(r,_)|r).zip(new_a.staged.values().map(|(r,_)|r))) {
            assert_eq!((a.numer(),a.denom()),(b.numer(),b.denom()));
        }
    }

    #[test]
    fn direct_response_split_keeps_ties_zero_previous_staged_and_codec_modes() {
        let mesh=Lattice::new(3);
        let codec=Some(MapCodec{mesh,grain:8,rows:2,columns:2});
        let map=vec![Rat::zero(),rat(1,8),rat(-1,4),rat(3,8)];
        let carry=Carry(BTreeMap::from([(0,rat(1,64)),(1,rat(-1,128)),(2,rat(1,33))]));
        for declared in [None,codec] {
            for release in [false,true] {
                if declared.is_none()&&release {continue;}
                let mut at=BudgetedCarry::new(mesh,8);
                at.staged.insert((Carrier::Map,0),(if release||declared.is_none(){rat(1,97)}else{Rat::zero()},BigInt::from(2)));
                at.staged.insert((Carrier::Map,1),(Rat::zero(),BigInt::from(-1)));
                for numerator in [-65i64,-64,-63,-1,0,1,63,64,65] {
                    pair(&carry,&at,&map,declared,release,&(vec![BigInt::from(numerator*6),BigInt::zero(),BigInt::from(-numerator*6),BigInt::from(6)],BigInt::from(768)));
                }
            }
        }
        let mut at=BudgetedCarry::new(mesh,8);
        at.staged.insert((Carrier::Map,0),(rat(1,97),BigInt::zero()));
        pair(&carry,&at,&map,codec,false,&(vec![BigInt::one();4],BigInt::from(13)));
        let (mut c,mut a,mut m)=(carry.clone(),at.clone(),map.clone());
        assert!(deposit_map_parts(&mut c,&mut a,codec,true,&mut m,&(vec![BigInt::one();4],BigInt::zero())).is_err());
        assert_eq!((c,a,m),(carry,at,map));
    }

    #[test]
    fn direct_response_split_wide_matched_reference_cost() {
        let bits=108_285usize;
        let denominator=((BigInt::one()<<bits)+BigInt::from(43))*BigInt::from(6);
        let dense=(BigInt::one()<<(bits-1253))+BigInt::from(7);
        let parts=(vec![-&dense*BigInt::from(6),BigInt::zero(),&dense*BigInt::from(18),dense*BigInt::from(6)],denominator);
        let mesh=Lattice::new(1265);
        let codec=Some(MapCodec{mesh,grain:8,rows:2,columns:2});
        let carry=Carry(BTreeMap::from([(0,Rat::new(BigInt::one(),BigInt::one()<<1270usize))]));
        let at=BudgetedCarry::new(Lattice::new(7),8464);
        let map=vec![Rat::zero();4];
        let (mut c,mut a,mut m)=(carry.clone(),at.clone(),map.clone());
        let old=std::time::Instant::now();
        let updates:Vec<_>=parts.0.iter().map(|n|Rat::new(n.clone(),parts.1.clone())).collect();
        deposit_map_releasing(&mut c,&mut a,codec,true,&mut m,&updates).unwrap();
        let old_ns=old.elapsed().as_nanos();
        let (mut c2,mut a2,mut m2)=(carry,at,map);
        let new=std::time::Instant::now();deposit_map_parts(&mut c2,&mut a2,codec,true,&mut m2,&parts).unwrap();let new_ns=new.elapsed().as_nanos();
        assert_eq!((c,a,m),(c2,a2,m2));
        eprintln!("response_integer_operation kind=DirectSplit synthetic_width={bits} old_ns={old_ns} new_ns={new_ns} exact_equal=true");
    }
}
pub(in crate::hnn::constitution) fn map_on_lattice(law:&NormalLaw,lattice:Lattice)->bool {
    match law.map_codec {Some(codec)=>codec.admits(law),None=>law.map.entries().iter().all(|x|lattice.contains(x))}
}
pub(in crate::hnn::constitution) fn admit_restored_map_codec(law:&NormalLaw)->Result<(),HnnError> {
    if law.map_codec.is_some_and(|codec|!codec.admits(law)) {
        return refuse("a restored receiving Map codec keeps its exact shape, units, mesh and half-open contemporary carry");
    }
    Ok(())
}
pub(in crate::hnn::constitution) fn write_map_codec(s:&mut String,codec:Option<MapCodec>) {
    match codec {None=>*s+="map-codec none\n",Some(c)=>*s+=&format!("map-codec {} {} {} {} {}\n",c.grain,c.rows,c.columns,c.mesh.exponent(),c.mesh.unit())}
}
pub(in crate::hnn::constitution) fn read_map_codec(lines:&mut std::str::Lines<'_>,map:&ExactRatMatrix)->Result<Option<MapCodec>,HnnError> {
    let words=next(lines,"the receiving Map codec")?.split_whitespace().collect::<Vec<_>>();
    if words==["map-codec","none"] {return Ok(None);}
    if words.len()!=6 || words[0]!="map-codec" {return refuse("a saved receiving Map codec descriptor");}
    let codec=MapCodec {grain:words[1].parse().map_err(|_|HnnError::ContinuingState {what:"the Map codec grain"})?,
        rows:words[2].parse().map_err(|_|HnnError::ContinuingState {what:"the Map codec rows"})?,
        columns:words[3].parse().map_err(|_|HnnError::ContinuingState {what:"the Map codec columns"})?,
        mesh:Lattice::new(words[4].parse().map_err(|_|HnnError::ContinuingState {what:"the Map codec mesh"})?)};
    // The explicit decoder unit binds the exponent before constructing a shifted
    // denominator. It remains present even when every current map entry is zero;
    // present-null must not discard its future-sensitive codec or carry.
    let unit=words[5].parse::<Rat>().map_err(|_|HnnError::ContinuingState {what:"the Map codec decoder unit"})?;
    if codec.grain==0 || codec.rows==0 || codec.columns==0 || (codec.rows,codec.columns)!=(map.rows(),map.columns())
        || unit.numer()!=&BigInt::one() || unit.denom().bits()!=u64::from(codec.mesh.exponent())+1
        || unit.denom().trailing_zeros()!=Some(u64::from(codec.mesh.exponent())) {
        return refuse("a saved receiving Map codec's finite actual extent and represented mesh");
    }
    Ok(Some(codec))
}
pub(in crate::hnn::constitution) fn admit_standard_deposit(theta:&Constitution,deposit:&Deposit)->Result<(),HnnError> {
    if deposit.linear().iter().any(|step|matches!(step.locus,LinearLocus::Receiving(ring)
        if theta.rings.get(ring).and_then(|ring|ring.receiving.as_ref()).is_some_and(|law|law.map_codec.is_some()))) {
        return refuse("an installed receiving Map codec is updated only by its actual endpoint certificate owner");
    }
    Ok(())
}

/// A finite predeclared family AND finite preview work. Halving cannot create an
/// unbounded candidate search, change a mesh or invent a positive reached margin.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionActionFamily {family:ReceivingPrecisionFamily,max_previews:usize}
impl ReceivingPrecisionActionFamily {
    pub fn declare(family:ReceivingPrecisionFamily,max_previews:usize)->Result<Self,HnnError> {
        if max_previews<family.cells.len().checked_mul(2).ok_or(HnnError::CountOverflow)? {
            return refuse("a precision action declares at least one actual moved/held preview per fixed cell");
        }
        Ok(Self {family,max_previews})
    }
}
/// A read-only exterior progress receipt of the complete native certificate.
/// No source, target, candidate authority or control is supplied by its observer.
/// Times and output storage belong to the observing caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceivingPrecisionProgress {
    pub stage: &'static str,
    pub cell: Option<ReceivingPrecisionCell>,
    pub prior_moving: bool,
    pub previews: usize,
    pub certificate_passes: usize,
    pub row_products: usize,
    pub workspace_bits: u64,
    pub locus: Option<Locus>,
    pub family: Option<Family>,
    pub step_exponent: Option<i64>,
    /// Actual widest rational operands at the named boundary, when reported.
    pub numerator_bits: Option<u64>,
    pub denominator_bits: Option<u64>,
}
pub type ReceivingPrecisionProgressObserver =
    std::sync::Arc<dyn Fn(&ReceivingPrecisionProgress) + Send + Sync>;
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum ReceivingPrecisionActionRefusal {NoReachedStep,NonpositiveActualAlignment,NullActualEndpoint,
    /// The actual own-R certificate fails on a proved constant represented endpoint
    /// for every smaller positive dyadic step. Other declared cells remain live.
    NoncontractiveFixedCell,
    PreviewWork,BitWorkspace,MaterialBudget,PriceOrPhase,AmbiguousPrice}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionActionCandidate {
    pub cell:ReceivingPrecisionCell,pub prior_moving:bool,pub eta:Rat,
    /// The actual retained map mesh (distinct from the Gram/chart locus mesh).
    pub map_mesh:Lattice,
    pub delta:ExactRatMatrix,pub precision_delta:ExactRatMatrix,
    pub normal_precision_product:ExactRatMatrix,pub pairings:Vec<ReceivingPrecisionPairing>,
    pub certificate:Option<CertifiedStep>,pub joint:Option<JointReading>,
    pub code:Option<ExactInterval>,pub phase:Option<Rat>,pub description_series:Vec<(&'static str,u64)>,
    pub complete_price:Option<ExactInterval>,pub retained_bits:u64,
    pub row_products:usize,pub wide_bits_peak:u64,pub refusal:Option<ReceivingPrecisionActionRefusal>,
    pub finite_box_precision_logits:Vec<Rat>,
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ReceivingPrecisionActionReading {
    pub candidates:Vec<ReceivingPrecisionActionCandidate>,pub selected:Option<usize>,
    pub previews:usize,pub setup_bits:u64,pub workspace_bits:u64,pub row_products:usize,
    /// Complete named algebraic work upper bounds, not wall-time or RSS.
    pub work_series:Vec<(&'static str,usize)>,pub hold:Option<ReceivingPrecisionActionRefusal>,
}

/// Private material token; public metadata cannot construct it. The common
/// publication owner still performs actual moved/held rereads and prior admission.
pub(crate) struct CertifiedPrecisionSuccessors {
    moved:(Constitution,DepositReading),held:Option<(Constitution,DepositReading)>,
}
impl CertifiedPrecisionSuccessors {
    pub(crate) fn into_parts(self)->((Constitution,DepositReading),Option<(Constitution,DepositReading)>) {
        (self.moved,self.held)
    }
}

struct Endpoint {theta:Constitution,reading:DepositReading,ratio:HolonRatio,code:ExactInterval,audit:ReceivingPrecisionActionCandidate}
pub(crate) struct PreparedPrecisionAction {
    pub(crate) reading:ReceivingPrecisionActionReading,
    successors:Option<CertifiedPrecisionSuccessors>,expected:Vec<(Constitution,HolonRatio,ExactInterval)>,
}
impl PreparedPrecisionAction {
    pub(crate) fn take_successors(&mut self)->Option<CertifiedPrecisionSuccessors> {self.successors.take()}
    pub(crate) fn validate(&self,theta:&Constitution,actual:&crate::hnn::reference::ArrivedReading)->Result<(),HnnError> {
        if self.expected.iter().any(|(expected,reading,code)|expected==theta&&code==&actual.code
            && matches!(&actual.ratio,crate::hnn::reference::ArrivedRatio::Categorical(ratio) if ratio==reading)) {Ok(())}
        else {refuse("an actual precision successor reread equals its certified original-producer endpoint ratio")}
    }
}

fn product(a:&ExactRatMatrix,b:&[Vec<Rat>])->Result<(ExactRatMatrix,u64),HnnError> {
    if b.len()!=a.columns()||b.iter().any(|row|row.len()!=b.len()) {return refuse("a precision product defect has the complete actual Gram shape");}
    let mut peak=0;let mut values=Vec::with_capacity(a.entries().len());
    for i in 0..a.rows() {for j in 0..a.columns() {
        let mut value=Rat::zero();let mut wide=0;
        for (k,row) in b.iter().enumerate() {
            let x=a.get(i,k)?;add(&mut wide,bits(x).checked_add(bits(&row[j])).ok_or(HnnError::CountOverflow)?)?;
            value+=x*&row[j];add(&mut wide,bits(&value))?;
        }
        peak=peak.max(wide);values.push(value);
    }}
    Ok((flat_matrix(a.rows(),a.columns(),values)?,peak))
}
fn description(law:&NormalLaw,index:usize)->Result<Vec<(&'static str,u64)>,HnnError> {
    // A length-prefixed byte code of the complete existing exact law serializer:
    // map, sparse carries, Gram, chart, prior and phase statistics, codec descriptor.
    // This is a description code, distinct from resident rational bits and RSS.
    let mut s=String::new();write_matrix(&mut s,"receiving",law.map());write_law(&mut s,law);
    Ok(vec![("complete normal-law byte code",u64::try_from(s.len()).ok().and_then(|n|n.checked_mul(8)).ok_or(HnnError::CountOverflow)?),
        ("byte-code length",gamma_bits(natural(s.len()+1))?),("fixed family choice",gamma_bits(natural(index+1))?)])
}
fn price(code:&ExactInterval,series:&[(&'static str,u64)])->Result<ExactInterval,HnnError> {
    let mut n=0;for (_,term) in series {add(&mut n,*term)?;}
    interval_sum(code,&ExactInterval::point(Rat::from_integer(BigInt::from(n)))).map_err(Into::into)
}
fn actual_code(core:&crate::hnn::reference::ComparisonCore,theta:&Constitution,faces:&Faces)->Result<ExactInterval,HnnError> {
    let trees=core.ratio.tree_faces(theta,&core.targets)?;
    let against=crate::hnn::pending::Against {faces:faces.clone(),trees};
    crate::hnn::reference::window_code_length(&core.ratio.scored(theta,&against,&core.targets)?.model)
}

impl Constitution {
    /// A read-only view of the ACTUAL retained Map decoder; no publication authority.
    pub fn receiving_precision_mesh(&self,ring:usize)->Option<(Lattice,u64)> {
        self.receiving_law(ring)?.map_codec.map(|c|(c.mesh,c.grain))
    }
    pub(crate) fn certified_receiving_precision(&self,comparison:&CompareReturn,
        declared:&ReceivingPrecisionActionFamily,retained:&BTreeSet<Locus>,issuer:&Issuer)
        ->Result<PreparedPrecisionAction,HnnError> {
        let family=&declared.family;let deposit=&comparison.deposit;self.admit_producer(deposit)?;
        if deposit.cut()!=Some(issuer.occurrence()) {return Err(HnnError::ForeignDeposit {commit:self.commit});}
        let witness=deposit.comparison_witness().ok_or(HnnError::Unadmitted {reason:"a precision action consumes an issued comparison"})?;
        crate::receiver::reception::comparison::check_witnessed_publication(witness,
            &crate::hnn::reference::ComparisonProvenance {occurrence:Some(issuer.occurrence()),commit:self.commit},&())
            .map_err(|reason|HnnError::Unadmitted {reason})?;
        let core=witness.payload();core.admit_receiving_precision_return(comparison)?;
        if deposit.contact_candidate_scope().is_some()||!deposit.joint_uncertainties().is_empty()
            || comparison.phases.len()!=1||comparison.phases[0].ring()!=family.ring||comparison.phases[0].grain()!=family.grain {
            return refuse("a precision action keeps its exact unrecorded receiving-only comparison domain");
        }
        let linear=deposit.linear().iter().filter(|step|step.locus==LinearLocus::Receiving(family.ring)).collect::<Vec<_>>();
        if linear.len()!=1 {return refuse("a precision action has one actually reached receiving map");}
        let step=linear[0];let locus=Locus::ReceivingMap(family.ring);let baseline=self.receiving_law(family.ring)
            .ok_or(HnnError::MissingReceivingMap {ring:family.ring})?;
        if baseline.receiving_release.is_some() {
            return refuse("an exact priced precision action has no bounded-reference family transport; use the ordinary bounded native response");
        }
        if !retained.contains(&locus)||family.feature_box.len()!=baseline.map.columns()
            || baseline.map_codec.is_some_and(|c|c.grain!=family.grain)
            || step.samples.len()!=core.faces.logits.len()
            || core.faces.logits.iter().any(|row|row.len()!=baseline.map.rows())
            || step.samples.iter().any(|sample|sample.feature.len()!=family.feature_box.len()
                || sample.covector.len()!=baseline.map.rows()
                || sample.feature.iter().zip(&family.feature_box).any(|(f,b)|f.abs()>*b)) {
            return refuse("a precision action retains every raw coordinate and its fixed receiver/feature-box units");
        }
        admit_restored_map_codec(baseline)?;
        if baseline.carrier!=crate::hnn::receiving::ReceivingCarrier::Anchor||baseline.phase.is_none()||baseline.located.is_none() {
            return refuse("the first precision action uses its actual ordinary Anchor receiving law");
        }
        let setup_bits=self.exact_bits().checked_mul(3).and_then(|b|b.checked_add(deposit.bits())).ok_or(HnnError::CountOverflow)?;
        if setup_bits>family.budget.bits {return refuse("the actual precision setup exceeds its pinned bit workspace");}
        let mut seed=self.clone();let ring=&mut seed.rings[family.ring];
        let mut material=LocusMaterial::ReceivingMap {receiving:&mut ring.receiving,tree:&mut ring.tree,population:&mut ring.population};
        let mut carries=Carries::new();let steps=[(0,LocusStep::Linear(step))];
        let region=self.prepare_at(locus,&steps,Some(&mut material),&mut carries).map_err(|(_,e)|e)?;
        let mut reading=ReceivingPrecisionActionReading {candidates:Vec::new(),selected:None,previews:0,
            setup_bits,workspace_bits:0,row_products:0,work_series:Vec::new(),hold:None};
        let Some((_,_,Some(prepared)))=region.linear.as_ref() else {return Ok(PreparedPrecisionAction {reading,successors:None,expected:Vec::new()});};
        add(&mut reading.setup_bits,prepared.law.carrier_bits().total())?;
        reading.workspace_bits=reading.setup_bits;
        if reading.setup_bits>family.budget.bits {return refuse("the actual precision setup exceeds its pinned bit workspace");}
        let initial=CertifiedStep::certify(&floor(&prepared.alignment),&(&ceiling(&prepared.moves)*rat(1,2)),
            &ceiling(&prepared.covector))?;
        let Some(initial)=initial else {return Ok(PreparedPrecisionAction {reading,successors:None,expected:Vec::new()});};
        let before_description=description(baseline,0)?;let before=price(&actual_code(core,self,comparison.forward.faces())?,&before_description)?;
        let before_phase=comparison.forward.excess();
        let (m,n,s)=(baseline.map.rows(),baseline.map.columns(),step.samples.len());
        let dense=n.checked_mul(n).and_then(|x|x.checked_mul(n)).ok_or(HnnError::CountOverflow)?;
        // Newton-Schulz's two products, residual certificate, and a possible
        // narrow-to-wide retry of each product. The existing rule bounds BOTH
        // actual initial chart preparation and actual located-prior recertification.
        let gram_norm=GramBlock::of(&prepared.law.gram,&prepared.law.chart.prior())?.norm;
        let mut prior_norm=gram_norm;
        if let (Some(pair),Some(Some(window)))=(&prepared.law.located,&region.terms) {
            let mut pair=pair.clone();pair.read(window,&prepared.source_pair_unit);
            let (j,_)=pair.member(prepared.law.chart.scale)?;
            let to=u32::try_from(i64::from(prepared.law.chart.scale)-j).map_err(|_|HnnError::CountOverflow)?;
            // Adding the actual prospective ridge shift to each diagonal grows
            // the row norm by at most the larger ridge plus the old row norm.
            prior_norm=gram_norm.max(to.max(prepared.law.chart.scale)).checked_add(1).ok_or(HnnError::CountOverflow)?;
        }
        let chart_bound=|norm:u32|->Result<usize,HnnError> {
            usize::try_from(prepared.rule.refinements(n,norm)).ok()
                .and_then(|r|r.checked_add(1)).and_then(|r|r.checked_mul(6)).and_then(|r|r.checked_mul(dense)).ok_or(HnnError::CountOverflow)
        };
        let setup_products=chart_bound(gram_norm)?.checked_add(s.checked_mul(n).and_then(|x|x.checked_mul(n+m)).ok_or(HnnError::CountOverflow)?).ok_or(HnnError::CountOverflow)?;
        reading.row_products=setup_products;
        reading.work_series.push(("Gram/chart/unit preparation upper bound",setup_products));
        if setup_products>family.budget.row_products {return refuse("the actual precision setup exceeds its pinned product-work budget");}
        let mut endpoints:Vec<[Option<Endpoint>;2]>=Vec::new();
        for (index,&cell) in family.cells.iter().enumerate() {
            let mut pair=[None,None];
            for (side,prior) in [PriorStep::Move,PriorStep::Hold].into_iter().enumerate() {
                let mut eta=initial.step.clone();let mut exponent=initial.exponent;
                loop {
                    if reading.previews==declared.max_previews {reading.hold=Some(ReceivingPrecisionActionRefusal::PreviewWork);break;}
                    reading.previews+=1;
                    let products=m.checked_mul(n).and_then(|p|p.checked_mul(n+12*s+4)).ok_or(HnnError::CountOverflow)?;
                    let prior_products=chart_bound(prior_norm)?;
                    let products=products.checked_add(prior_products).ok_or(HnnError::CountOverflow)?;
                    reading.row_products=reading.row_products.checked_add(products).ok_or(HnnError::CountOverflow)?;
                    if reading.row_products>family.budget.row_products {reading.hold=Some(ReceivingPrecisionActionRefusal::PreviewWork);break;}
                    reading.work_series.push(("complete prox/phase/prior + endpoint/Fisher/pairing/product products",products));
                    reading.work_series.push(("native and precision Map splits",2*m*n));
                    reading.work_series.push(("own/joint certificate and original target-face reads",2+s));
                    let mut at=region.stroke.clone().ok_or(HnnError::Lattice {locus})?;
                    let (mut law,chart)=prepared.native_successor(&eta,&mut at,step.locus,&step.samples,&region.terms,prior)?;
                    let native_map=law.map.clone();let native_total=(0..m*n).map(|i|&law.map.entries()[i]+law.map_carry.at(i)).collect::<Vec<_>>();
                    let native_mesh=law.map_codec.map_or(self.lattice(locus)?,|codec|codec.mesh);
                    let (image,mut wide)=encode(&law,cell,native_mesh)?;
                    if let ReceivingPrecisionCell::Fixed(mesh)=cell {
                        law.map=image.decode_map()?;law.map_carry=Carry(image.carry.iter().enumerate()
                            .filter(|(_,r)|!r.is_zero()).map(|(i,r)|(i,r.clone())).collect());
                        law.map_codec=Some(MapCodec {mesh,grain:family.grain,rows:m,columns:n});
                        admit_restored_map_codec(&law)?;
                    }
                    if (0..m*n).any(|i|&law.map.entries()[i]+law.map_carry.at(i)!=native_total[i]) {
                        return refuse("precision re-expression conserves the entire completed native map plus carry");
                    }
                    let delta=matrix_difference(&law.map,&baseline.map)?;let precision_delta=matrix_difference(&law.map,&native_map)?;
                    let (normal_precision_product,product_wide)=product(&precision_delta,&law.gram)?;wide=wide.max(product_wide);
                    let finite_box_precision_logits=precision_delta.to_rows().iter().map(|row|row.iter().zip(&family.feature_box).map(|(d,f)|d.abs()*f).sum::<Rat>()).collect();
                    let unit=flat_matrix(m,n,delta.entries().iter().map(|x|x/&eta).collect())?;
                    let (moves,oscillation,alignment)=receiving_fisher_face(&step.samples,&unit.to_rows()).ok_or(HnnError::Unadmitted {reason:"a precision endpoint has its original reached Fisher face"})?;
                    let defect=odometer_alignment_defect(&step.samples,&unit.to_rows()).ok_or(HnnError::Unadmitted {reason:"a precision endpoint has its original odometer bound"})?;
                    let lower=&alignment-&defect;
                    let actual_covector=step.samples.iter().flat_map(|sample|sample.covector.iter().map(move |g|sample.weight.abs()*g.abs())).max().unwrap_or_else(Rat::zero);
                    let covector=ceiling(&oscillation.max(Rat::one()).max(actual_covector));
                    let mut logits=comparison.forward.faces().logits.clone();let mut pairings=Vec::new();
                    let native_delta=matrix_difference(&native_map,&baseline.map)?;
                    for (station,sample) in step.samples.iter().enumerate() {
                        let native_logits=native_delta.apply(&sample.feature)?;let neighbor_logits=delta.apply(&sample.feature)?;
                        let pairing=|x:&[Rat]|sample.covector.iter().zip(x).map(|(g,x)|g*x).sum::<Rat>();
                        let native=pairing(&native_logits);let neighbor=pairing(&neighbor_logits);
                        for (x,d) in logits[station].iter_mut().zip(&neighbor_logits) {*x+=d;}
                        pairings.push(ReceivingPrecisionPairing {station,native:native.clone(),neighbor:neighbor.clone(),precision_change:neighbor-native,
                            native_logits,phase_displacement:neighbor_logits.iter().skip(1).step_by(2).map(|x|x/integer(2)).collect(),neighbor_logits});
                    }
                    let ratio=ratio_at(&comparison.forward,logits,family.grain)?;
                    let phase=ratio.excess();let series=description(&law,index)?;
                    let mut next=self.clone();next.rings[family.ring].receiving=Some(law);
                    next.commit=self.commit.checked_add(1).ok_or(HnnError::CountOverflow)?;
                    if at.moved {next.clocks.insert(locus,at.clock());}
                    if !next.on_lattice() {return refuse("a precision candidate retains its complete map/Gram/carry lattice admission");}
                    let code=actual_code(core,&next,ratio.faces())?;let complete_price=price(&code,&series)?;
                    let retained_bits=next.bits_within(retained);
                    let mut payload=next.exact_bits();add(&mut payload,image.stored_bits()?)?;
                    // The complete byte-code String is actually materialized;
                    // temporary count images are NOT the retained rational layout.
                    for (_,term) in &series {add(&mut payload,*term)?;}
                    for matrix in [&delta,&precision_delta,&normal_precision_product,&unit] {for x in matrix.entries() {add(&mut payload,bits(x))?;}}
                    for pair in &pairings {for x in pair.native_logits.iter().chain(&pair.neighbor_logits).chain(&pair.phase_displacement) {add(&mut payload,bits(x))?;}}
                    add(&mut reading.workspace_bits,payload)?;wide=wide.max(payload);
                    let mut audit=ReceivingPrecisionActionCandidate {cell,prior_moving:side==0,eta:eta.clone(),map_mesh:next.receiving_law(family.ring).expect("actual law").map_codec.map_or(native_mesh,|c|c.mesh),delta:delta.clone(),precision_delta,
                        normal_precision_product,pairings,certificate:None,joint:None,code:Some(code),phase:Some(phase.clone()),
                        description_series:series,complete_price:Some(complete_price.clone()),retained_bits,row_products:products,wide_bits_peak:wide,refusal:None,finite_box_precision_logits};
                    let refusal=if retained_bits>self.budget {Some(ReceivingPrecisionActionRefusal::MaterialBudget)}
                        else if reading.workspace_bits.checked_add(wide).is_none_or(|b|b>family.budget.bits) {Some(ReceivingPrecisionActionRefusal::BitWorkspace)}
                        else if delta.entries().iter().all(Zero::is_zero) {Some(ReceivingPrecisionActionRefusal::NullActualEndpoint)}
                        else if !lower.is_positive() {Some(ReceivingPrecisionActionRefusal::NonpositiveActualAlignment)} else {None};
                    if let Some(refusal)=refusal {audit.refusal=Some(refusal);reading.candidates.push(audit);break;}
                    let curvature=rat(1,2)*ceiling(&moves);let mut certified=CertifiedStep::certify(&floor(&lower),&curvature,&covector)?.ok_or(HnnError::Unadmitted {reason:"an actual precision endpoint has positive own alignment"})?;
                    if certified.step>eta {certified.step=eta.clone();certified.exponent=exponent;}
                    if certified.step<eta {eta=certified.step;exponent=certified.exponent;continue;}
                    let bound=root_ceiling(&ceiling(&moves));let joint=JointReading::read(&rat(1,2),[(&eta,&certified.alignment,&bound)]);
                    if !joint.holds() {eta/=integer(2);exponent=exponent.checked_sub(1).ok_or(HnnError::CountOverflow)?;continue;}
                    audit.certificate=Some(certified.clone());audit.joint=Some(joint.clone());
                    if complete_price.upper>&before.lower+&family.code_margin||phase>&before_phase+&family.phase_margin {
                        audit.refusal=Some(ReceivingPrecisionActionRefusal::PriceOrPhase);reading.candidates.push(audit);break;
                    }
                    let old_norm=self.readout_base(family.ring)?;let unit_norm=ceiling(&spectral_norm(m,n,unit.entries()));
                    let ray=&old_norm+&eta*unit_norm;let readout=&ray*&ray;
                    let released=at.released().into_iter().map(|(c,i,e)|(locus,c,i,e)).collect::<Vec<_>>();
                    let released_bits=released.iter().map(|(_,_,_,x)|bits(x)).sum();
                    let returned=DepositReading {storage_growth:Rat::zero(),storage_product:self.storage_product.clone(),
                        unresolved_contact_material:self.carries.iter().filter(|((l,c),_)|retained.contains(l)&&matches!(l,Locus::Channel(_))&&matches!(c,Carrier::Factor(_)|Carrier::FactorScale(_)))
                            .flat_map(|((l,c),carry)|carry.0.iter().map(|(i,r)|(*l,*c,*i,r.clone()))).collect(),
                        steps:vec![(locus,StepReading {family:Family::Map,step:certified,gain:Rat::one(),moves,bound,readout,amplitude:Rat::one(),actual_null:Some(false),contact_candidate_scope:None})],
                        joint:Some(joint),amplitude:next.amplitude()?,commit:next.commit,bits:next.exact_bits(),budget:self.budget,loci:vec![locus],
                        released,released_bits,stepped:at.stepped(),vanished:Vec::new(),refined:Vec::new(),held_certified:Vec::new(),charts:vec![(locus,chart)],
                        landmarks:0,backtracks:at.backtracks().to_vec(),lobe:None,lock:None,pumped:None,loaded:None,contact_candidate_scope:None,
                        joint_contact_deltas:Vec::new(),joint_receiver_deltas:vec![(locus,delta)],prior_certificate:None,forgotten:Vec::new(),answer_change:Vec::new()};
                    pair[side]=Some(Endpoint {theta:next,reading:returned,ratio,code:audit.code.clone().expect("priced"),audit});break;
                }
            }
            endpoints.push(pair);
        }
        let mut chosen=Vec::new();
        for (index,pair) in endpoints.iter().enumerate() {
            let Some(moved)=pair[0].as_ref() else {continue;};
            let choice=if moved.reading.prior_moved() {
                let Some(held)=pair[1].as_ref() else {continue;};
                if crate::hnn::word::continuation::decide(&held.code,&held.ratio.excess(),&moved.code,&moved.ratio.excess(),crate::hnn::word::continuation::reading_identity(&held.ratio,&moved.ratio)).is_ok() {0} else {1}
            } else {0};
            chosen.push((index,choice));
        }
        // Every offered family's setup, splits, certificate and re-preview was
        // executed BEFORE this choice, so the full scan work is common to all.
        let winner=if reading.hold.is_some() {None} else {chosen.iter().copied().find(|&(i,side)|chosen.iter().all(|&(j,other)|i==j||{
            let a=&endpoints[i][side].as_ref().expect("eligible").audit;let b=&endpoints[j][other].as_ref().expect("eligible").audit;
            a.complete_price.as_ref().expect("priced").upper<b.complete_price.as_ref().expect("priced").lower
                && a.phase<=b.phase&&a.retained_bits<=b.retained_bits
        }))};
        if winner.is_none()&&reading.hold.is_none() {reading.hold=Some(ReceivingPrecisionActionRefusal::AmbiguousPrice);}
        let mut expected=Vec::new();let mut successors=None;
        for (index,pair) in endpoints.into_iter().enumerate() {
            if winner.is_some_and(|(i,_)|i==index) {
                let [Some(moved),held]=pair else {unreachable!("eligible move")};
                reading.selected=Some(reading.candidates.len()+winner.expect("selected").1);
                expected.push((moved.theta.clone(),moved.ratio.clone(),moved.code.clone()));reading.candidates.push(moved.audit);
                let held=if moved.reading.prior_moved() {let held=held.expect("eligible held");expected.push((held.theta.clone(),held.ratio.clone(),held.code.clone()));reading.candidates.push(held.audit);Some((held.theta,held.reading))} else {None};
                successors=Some(CertifiedPrecisionSuccessors {moved:(moved.theta,moved.reading),held});
            } else {for endpoint in pair.into_iter().flatten() {reading.candidates.push(endpoint.audit);}}
        }
        Ok(PreparedPrecisionAction {reading,successors,expected})
    }
}

#[cfg(test)]
mod codec_tests {
    use super::*;
    #[test]
    fn exact_map_codec_keeps_signed_ties_and_same_deposit_prior_carry() {
        let codec=MapCodec {mesh:Lattice::new(3),grain:16,rows:2,columns:2};
        let unit=codec.mesh.unit();let half=&unit/integer(2);
        // Gram/locus mesh deliberately differs; Map q is in its OWN mesh.
        for sign in [-1,1] {for old in [Rat::zero(),-&half,rat(1,3)*&unit] {
            let mut values=vec![Rat::zero();4];let mut carry=Carry::default();
            if !old.is_zero() {carry.0.insert(0,old.clone());}
            let mut at=BudgetedCarry::new(Lattice::new(0),7);
            let first=integer(sign)*&half;
            deposit_map(&mut carry,&mut at,Some(codec),&mut values,&[first.clone(),Rat::zero(),Rat::zero(),Rat::zero()]).unwrap();
            assert_eq!(&values[0]+carry.at(0),&old+&first);
            let expected=codec.mesh.div_rem(&(&old+&first));
            assert_eq!(values[0],Rat::new(expected.0.clone(),codec.mesh.scale()));assert_eq!(carry.at(0),expected.1);
            // Actual located-prior formula deposits (x-1)(W+r) into the SAME
            // current stroke. This is an independent algebraic conservation read.
            let previous=&values[0]+carry.at(0);let update=integer(2)*&previous;
            deposit_map(&mut carry,&mut at,Some(codec),&mut values,&[update,Rat::zero(),Rat::zero(),Rat::zero()]).unwrap();
            assert_eq!(&values[0]+carry.at(0),integer(3)*previous);
            assert!(carry.at(0)>=-&half&&carry.at(0)<half);
            assert!(at.released().is_empty());assert_eq!(at.clock(),7);
            assert_eq!(at.staged[&(Carrier::Map,0)].1,(&values[0]/&unit).to_integer());
            let before=(values.clone(),carry.clone(),at.clone());
            assert!(deposit_map(&mut carry,&mut at,Some(codec),&mut values,&[Rat::zero()]).is_err());
            assert_eq!(before,(values,carry,at));
        }}
        eprintln!("exact_map_codec signed_ties=true nonzero_carry=true same_deposit_prior=true foreign_extent_zero_writes=true");
    }
}
