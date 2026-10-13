//! Exterior finite-workload resource derivation. No coordinate or pressure reaches a learner.
use super::*;
use holonics::hnn::propagation::Operands;
use holonics::hnn::constitution::Locus;
use holonics::hnn::chart::ChartKey;
use holonics::hnn::Constitution;

pub struct Plan {
    pub ratios: usize,
    pub bits_extra: u64,
    pub model_extra_bytes: u64,
    pub state_scales: Vec<Rat>,
    pub raw_units: Vec<Rat>,
    pub mesh: Vec<Vec<Rat>>,
    pub max_num_bits: u64,
    pub max_den_bits: u64,
}
fn bits(x: &Rat) -> u64 { x.numer().bits()+x.denom().bits() }
fn integer_bits(n: usize) -> u64 { u64::from(usize::BITS-n.leading_zeros()) }
fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while !b.is_zero() { let r=&a%&b; a=b; b=r; } a.abs()
}
fn denominator(xs: &[Rat]) -> BigInt {
    xs.iter().fold(BigInt::from(1),|a,x| { let g=gcd(a.clone(),x.denom().clone()); a/g*x.denom() })
}
fn packed_bits(xs: &[Rat]) -> u64 {
    let d=denominator(xs);
    xs.iter().fold(d.bits(),|b,x| b+(x.numer()*(&d/x.denom())).bits())
}
fn packed_bound(s: usize, amplitude: &Rat, d: &BigInt) -> u64 {
    let n=(amplitude*Rat::from_integer(d.clone())).ceil().to_integer().bits();
    s as u64*n+d.bits()
}
fn decoded_bound(s: usize, amplitude: &Rat, d: &BigInt) -> u64 {
    let n=(amplitude*Rat::from_integer(d.clone())).ceil().to_integer().bits();
    s as u64*(n+d.bits())
}
fn matrix_bits(m:&ExactRatMatrix) -> u64 {
    (m.rows()+m.columns()) as u64+m.entries().iter().map(bits).sum::<u64>()
}
fn shape_bits(shape:&EndChange) -> u64 {
    values(shape).count() as u64 + shape.storage.iter().map(Vec::len)
        .chain(shape.arrivals.iter().flat_map(|p|p.iter().map(Vec::len)))
        .chain(shape.states.iter().flat_map(|p|p.iter().map(Vec::len)))
        .chain(shape.resonators.iter().flatten().flat_map(|p|p.iter().map(Vec::len)))
        .chain(shape.resonator_phases.iter().flatten().copied()).map(integer_bits).sum::<u64>()
}
// Same visible numerical extent charged by integral::operand_bits; all actual solved matrices.
fn operand_bits(ops:&Operands, recording_solve:&[Rat]) -> Result<u64,Box<dyn Error>> {
    let mut b=bits(ops.step());
    for r in ops.rings() {
        b+=bits(r.admittance())+matrix_bits(r.element())+matrix_bits(r.passive())
            +matrix_bits(r.contrast())+matrix_bits(&r.solve()?)+r.sheets().len() as u64;
    }
    for c in ops.contacts() {
        let (from,to)=c.ends();
        b+=(from+to) as u64+bits(c.conductance());
        for m in [c.forms().0,c.forms().1,c.forms().2,c.operator()] { b+=matrix_bits(m); }
        b+=matrix_bits(&c.solve()?)+bits(&c.exponent().quadrance)+bits(&c.exponent().exponent)
            +c.exponent().carry.bits()+c.exponent().phase;
    }
    for (g,r) in ops.resonators().iter().enumerate() {
        if let Some(r)=r {
            require(r.phases()==1,"this profile has one unpumped recording phase")?;
            b+=bits(r.admittance())+bits(r.hop());
            for m in [r.material().forms().0,r.material().forms().1,r.material().forms().2,r.operator(0),r.stiffness(0)] { b+=matrix_bits(m); }
            b+=bits(r.operator_norm(0))+bits(&r.certificate(0))
                +(2*r.width()) as u64+recording_solve.iter().map(bits).sum::<u64>()+g as u64;
        }
    }
    for x in ops.surfaces().iter().flatten() { b+=bits(x); }
    for g in 0..ops.rings().len() {
        b+=ops.weights(g).iter().chain(ops.exact_weights(g)).map(bits).sum::<u64>()
            +bits(ops.junction_certificate(g))+ops.incident(g).iter().map(|x|*x as u64).sum::<u64>();
    }
    for c in ops.charts() {
        b+=bits(&c.certificate)+bits(&c.target)+c.width as u64+u64::from(c.steps);
        b+=match c.key { ChartKey::Ring(g)=>g as u64,ChartKey::Contact{contact,carry}=>contact as u64+carry.bits() };
    }
    Ok(b)
}
pub fn scales(ops:&Operands, shape:&EndChange) -> Vec<Rat> {
    let mut out=vec![integer(1);shape.storage.iter().map(Vec::len).sum::<usize>()
        +shape.arrivals.iter().flatten().map(Vec::len).sum::<usize>()];
    for ([u,w],c) in shape.states.iter().zip(ops.contacts()) {
        out.extend(vec![ops.step()*c.conductance();u.len()]); out.extend(vec![c.conductance().clone();w.len()]);
    }
    for (g,state) in shape.resonators.iter().enumerate() {
        if let Some([u,w])=state { let r=ops.resonators()[g].as_ref().expect("declared loaded state");
            out.extend(vec![ops.step()*r.admittance();u.len()]); out.extend(vec![r.admittance().clone();w.len()]); }
    }
    out
}
fn zero_recording(x:&mut EndChange,audio:usize) {
    if let Some(pair)=&mut x.resonators[audio] { for v in pair.iter_mut().flatten() { *v=Rat::zero(); } }
}
pub fn fill(shape:&EndChange, data:&[Rat]) -> EndChange {
    let mut out=shape.clone();
    let slots=out.storage.iter_mut().flatten().chain(out.arrivals.iter_mut().flatten().flatten())
        .chain(out.states.iter_mut().flatten().flatten()).chain(out.resonators.iter_mut().flatten().flatten().flatten());
    for (slot,x) in slots.zip(data) { *slot=x.clone(); } out
}
// Exact floor(x+1/2), including signed native ties upward; prospective mesh only.
fn nearest(x:&Rat,q:&Rat)->Rat {
    let scaled=x/q; let n:BigInt=scaled.numer()*BigInt::from(2)+scaled.denom(); let d:BigInt=scaled.denom()*BigInt::from(2);
    let mut k=&n/&d; if n.is_negative() && !(&n%&d).is_zero() { k-=1; }
    Rat::from_integer(k)*q
}
fn ceil_mesh(x:&Rat,q:&Rat)->Rat { let y=x/q; Rat::from_integer((y.numer()+y.denom()-1)/y.denom())*q }
// The envelope is a radius budget only. It grants no amplitude cap or useful-output claim.
pub fn actual_envelopes(plan:&Plan, columns:&[EndChange],audio:usize)->Result<Vec<EndChange>,Box<dyn Error>> {
    require(columns.len()==plan.raw_units.len(),"full parameter population at finite installation")?;
    let mut out=Vec::with_capacity(columns.len());
    for (j,column) in columns.iter().enumerate() {
        let initial=values(column).zip(&plan.mesh[j]).zip(&plan.state_scales)
            .map(|((x,q),scale)|ceil_mesh(&(x-nearest(x,q)).abs(),q)/scale)
            .max().unwrap_or_else(Rat::zero);
        let quantum=&plan.mesh[j][0]/&plan.state_scales[0];
        let mut radius=initial;
        for _ in 0..62 { radius=integer(64)*radius+rat(3,2)*&quantum; }
        let mut envelope=fill(column,&plan.state_scales.iter().map(|s|s*&radius).collect::<Vec<_>>());
        zero_recording(&mut envelope,audio); out.push(envelope);
    }
    Ok(out)
}
pub fn derive(ops:&Operands,theta:&Constitution,shape:&EndChange,audio:usize,recording_solve:&[Rat]) -> Result<Plan,Box<dyn Error>> {
    let s=values(shape).count(); let p:usize=(0..ops.contacts().len()).map(|a|
        [theta.contact_storage(a),theta.contact_stiffness(a),theta.contact_dissipation(a)].iter().map(|m|m.rows()*m.columns()).sum::<usize>()).sum();
    require((s,p)==(160,96),"actual full29 sensitivity dimensions")?;
    let extent=6*p*s+s+p+1;
    let state_scales=scales(ops,shape);
    let raw_units=(0..ops.contacts().len()).flat_map(|a| [theta.contact_storage(a),theta.contact_stiffness(a),theta.contact_dissipation(a)]
        .into_iter().map(move |m|(a,m.rows()*m.columns())))
        .flat_map(|(a,n)|std::iter::repeat_n(theta.lattice(Locus::Channel(a)).expect("declared raw lattice").unit(),n)).collect::<Vec<_>>();
    require(raw_units.len()==p && raw_units.iter().all(|q|q==&Lattice::new(7).unit()),"actual channel units match derived ceil_log2(2*16*4)=7")?;
    let state_unit=ops.lattice().expect("preflight native lattice").transient().unit();
    let grain=rat(1,65536);
    let mesh=raw_units.iter().map(|u|state_scales.iter().map(|scale|&grain*&state_unit*scale/u).collect::<Vec<_>>()).collect::<Vec<_>>();
    let mut worst_envelopes=Vec::with_capacity(p);
    for j in 0..p {
        let q=&mesh[j][0]/&state_scales[0]; let mut e=q.clone();
        for _ in 0..62 { e=integer(64)*e+rat(3,2)*&q; }
        let mut envelope=fill(shape,&state_scales.iter().map(|scale|scale*&e).collect::<Vec<_>>());
        zero_recording(&mut envelope,audio); worst_envelopes.push(envelope);
    }
    // Executed charts divide 2^32. Two appearances give 2^64; recorded basis blocks additionally
    // use actual M^-1, Y^-1, K, and midpoint 1/2. Live recording J/E is zero, but cache keeps them.
    let r=ops.resonators()[audio].as_ref().expect("actual recording");
    let dop: BigInt=(BigInt::from(1)<<64)*denominator(recording_solve)*r.admittance().numer().abs()
        *denominator(r.material().forms().1.entries())*BigInt::from(2);
    let raw_envelope=values(&worst_envelopes[0]).map(|x|x.abs()).max().unwrap_or_else(Rat::zero);
    let amplitude=Rat::from_integer(BigInt::from(1)<<392)+&raw_envelope;
    let dm=denominator(&mesh[0]);
    let dcold=BigInt::from(1)<<173; // two actual ticks: 2*64+45
    let centre=packed_bound(s,&amplitude,&dm);
    let radius=packed_bound(s,&raw_envelope,&dm);
    let per_shape=shape_bits(shape);
    let policy_vectors=mesh.iter().map(|m|2*packed_bits(m)).sum::<u64>()
        +worst_envelopes.iter().map(|e|packed_bits(&values(e).cloned().collect::<Vec<_>>())).sum::<u64>();
    let policy_rats=worst_envelopes.iter().flat_map(values).map(bits).sum::<u64>()
        +state_scales.iter().map(|x|bits(&(&state_unit*x))).sum::<u64>()+raw_units.iter().map(bits).sum::<u64>()+bits(&grain);
    let metadata=(0..2usize).flat_map(|a|(0..3usize).flat_map(move |f|(0..4usize).flat_map(move |i|(0..4usize).map(move |j|[a,f,i,j]))))
        .flatten().map(integer_bits).sum::<u64>()
        +[p,s,extent,p*64,s*64,32,64,0,1,32,16,11].into_iter().map(integer_bits).sum::<u64>()+64;
    let refs=ops.contacts().iter().map(|c|bits(c.conductance())).sum::<u64>();
    let finite_carried=p as u64*(centre+radius+2*per_shape)+policy_vectors+policy_rats+metadata+refs;
    let cold_carried=p as u64*(packed_bound(s,&Rat::from_integer(BigInt::from(1)<<392),&dcold)+per_shape)+metadata+refs;
    let operator_matrix=2*((s*s) as u64*(dop.bits()+6)+dop.bits());
    let stamp=operand_bits(ops,recording_solve)?+2*per_shape+2*integer_bits(s);
    let dt=&dop*&dm;
    let forced=Rat::from_integer(BigInt::from(1)<<392);
    let affine_amplitude=integer(64)*&amplitude+&forced;
    let transient=centre+radius+packed_bound(s,&forced,&(BigInt::from(1)<<45))+per_shape
        +3*mesh[0].iter().map(bits).sum::<u64>()
        +decoded_bound(s,&affine_amplitude,&dt)+decoded_bound(s,&amplitude,&dm)
        +decoded_bound(s,&(integer(64)*&raw_envelope),&dt)+decoded_bound(s,&raw_envelope,&dm);
    let cache=operator_matrix+stamp+transient;
    let bits_extra=finite_carried.max(cold_carried)+cache;
    let max_num_bits=(affine_amplitude*Rat::from_integer(dt.clone())).ceil().to_integer().bits().max(566);
    let max_den_bits=dt.bits().max(174);
    // Heap MODEL uses explicit body/limb series, not the semantic exact-bit gate.
    let limb_bytes=8*((max_num_bits+63)/64+(max_den_bits+63)/64);
    let packed_limb_bytes=8*((max_num_bits+63)/64);
    let columns_body=(p*s) as u64*64; // one zero numerical shape skeleton per column
    let five_packed=(5*p*s) as u64*(32+packed_limb_bytes)+5*p as u64*32;
    let policy_body=(p*s+s+p+1) as u64*(64+limb_bytes);
    let six_point_equivalents=6*(columns_body+five_packed+policy_body);
    let compiled=(2*s*s) as u64*(32+8*((dop.bits()+6+63)/64));
    let three_compiling_equivalents=3*compiled;
    let four_operand_equivalents=4*1_146_016; // prior actual full29 native operand extent, same law
    let five_theta_equivalents=5*1_335_680; // prior actual full29 Theta resident value extent, same law
    let decode_output=(2*p*s) as u64*(64+limb_bytes);
    let transient_four_threads=(4*7*s) as u64*(64+limb_bytes);
    let allocator_model=(6*6*p*s+2*s*s+2*p*s+4*7*s) as u64*32;
    let model_body=six_point_equivalents+three_compiling_equivalents+four_operand_equivalents
        +five_theta_equivalents+decode_output+transient_four_threads+allocator_model;
    let model_extra_bytes=2*model_body;
    println!("policy finite_extent={extent} finite_carried_bits_upper={finite_carried} cold_two_tick_carried_bits_upper={cold_carried} operator_matrix_bits_upper={operator_matrix} operand_stamp_bits_upper={stamp} transient_bits_upper={transient} J_bits_extra={bits_extra} numerator_width_upper={max_num_bits} denominator_width_upper={max_den_bits} envelope_ticks=62 norm_inf_upper=64 quantum_norm=1/1048576 mesh_rule=native_transient_times_hG_G_hY_Y_over_raw_channel_times_1/65536");
    println!("allocation MODEL limb_bytes_per_decoded_rat={limb_bytes} six_point_equivalents_bytes={six_point_equivalents} three_compiling_equivalents_bytes={three_compiling_equivalents} four_operand_equivalents_bytes={four_operand_equivalents} five_theta_equivalents_bytes={five_theta_equivalents} decode_output_bytes={decode_output} transient_four_threads_bytes={transient_four_threads} allocator_headers_model_bytes={allocator_model} body_series_bytes={model_body} uncertainty_factor=2 extra_bytes={model_extra_bytes} cold_baseline=remeasured_no_heap_theorem reservation_bytes=8589934592");
    Ok(Plan{ratios:extent,bits_extra,model_extra_bytes,state_scales,raw_units,mesh,max_num_bits,max_den_bits})
}
