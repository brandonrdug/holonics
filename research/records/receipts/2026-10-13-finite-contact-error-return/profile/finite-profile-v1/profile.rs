//! Private finite apparatus profile. This is an exterior measurement, not a new learner.
mod bank_owner;
mod policy;

use std::error::Error;
use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::mem::size_of;
use std::time::Instant;
use holonics::hnn::Charts;
use holonics::hnn::constitution::Lattice;
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::field::FieldMaterial;
use holonics::hnn::propagation::{PreparedOperands, PreparedRecording, junction_weights};
use holonics::hnn::reference::{RecordingDeclaration, Reference};
use holonics::hnn::wave::MatchedWave;
use holonics::hnn::word::{EndChange, Word};
use holonics::hnn::word::variation::VariationBudget;
use holonics::hnn::{Current, SourceMoment};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer, rat};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

const SOURCE_PIN: &str = "UNSEALED-finite-contact-error-v25";
const SAMPLES: usize = 64;
const WORDS: usize = 32;
const COORDINATE_RATIOS: usize = 15_360;
const UNIT_UPPER_NS: u128 = 6_891_188_590;
const PROJECTION_NS: u128 = 241_191_600_650;
const COLUMN_TICKS: usize = 6_144;
const DEADLINE_NS: u128 = 300_000_000_000;


fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
fn require(condition: bool, message: &'static str) -> Result<(), Box<dyn Error>> {
    if !condition { return Err(invalid(message).into()); }
    Ok(())
}
fn values(change: &EndChange) -> impl Iterator<Item=&Rat> {
    change.storage.iter().flatten()
        .chain(change.arrivals.iter().flatten().flatten())
        .chain(change.states.iter().flatten().flatten())
        .chain(change.resonators.iter().flatten().flatten().flatten())
}
fn norm(matrix: &ExactRatMatrix) -> Rat {
    (0..matrix.rows()).map(|row| matrix.row(row).expect("native row")
        .iter().map(|x| x.abs()).sum::<Rat>()).max().unwrap_or_else(Rat::zero)
}
fn dyadic(values: impl IntoIterator<Item=Rat>, exponent: usize) -> bool {
    let denominator = BigInt::from(1) << exponent;
    values.into_iter().all(|value| (&denominator % value.denom()).is_zero())
}
fn widths<'a>(values: impl IntoIterator<Item=&'a Rat>) -> (u64,u64,u64,usize) {
    values.into_iter().fold((0,0,0,0), |(n,d,b,c), value|
        (n.max(value.numer().bits()), d.max(value.denom().bits()),
         b + value.numer().bits() + value.denom().bits(), c+1))
}
fn memory() -> (u64,u64) {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let read = |key: &str| status.lines().find_map(|line| line.strip_prefix(key))
        .and_then(|line| line.split_whitespace().next())
        .and_then(|n| n.parse::<u64>().ok()).unwrap_or(0);
    (read("VmRSS:"), read("VmHWM:"))
}
fn flush() -> Result<(), Box<dyn Error>> { io::stdout().flush()?; Ok(()) }

// This narrow extent comes from the supplied raw file, without scanning, selecting,
// replacing, omitting, or printing any sample. Offset names a cold calibration fragment.
fn pressures(path: &str, offset: u64) -> Result<Vec<Rat>, Box<dyn Error>> {
    let mut file = File::open(path).map_err(|_| invalid("cannot open supplied raw s16 input"))?;
    let byte_offset = offset.checked_mul(2).ok_or_else(|| invalid("input offset overflow"))?;
    file.seek(SeekFrom::Start(byte_offset)).map_err(|_| invalid("cannot seek supplied s16 fragment"))?;
    let mut bytes = [0u8; 2*SAMPLES];
    file.read_exact(&mut bytes).map_err(|_| invalid("input does not contain the declared complete fragment"))?;
    let samples = bytes.chunks_exact(2).map(|x|
        Rat::new(BigInt::from(i16::from_le_bytes([x[0],x[1]])), BigInt::from(1) << 15)
    ).collect::<Vec<_>>();
    require(samples.iter().any(|x| !x.is_zero()), "declared fragment contains no nonzero pressure")?;
    require(samples.iter().all(|x| x.abs() <= integer(1)), "s16 amplitude precondition")?;
    Ok(samples)
}

// Private exact-component evidence, not retained machine state or a learner input.
fn exact_bytes(out: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    out.write_all(&(bytes.len() as u64).to_le_bytes())?; out.write_all(bytes)
}
fn exact_rat(out: &mut impl Write, x: &Rat) -> io::Result<()> {
    exact_bytes(out, &x.numer().to_signed_bytes_le())?;
    exact_bytes(out, &x.denom().to_signed_bytes_le())
}
fn exact_end(out: &mut impl Write, x: &EndChange) -> io::Result<()> {
    // Layout and actual discrete phase tags accompany all ordered rational cells.
    let layout = format!("{:?}|{:?}|{:?}|{:?}|{:?}",
        x.storage.iter().map(Vec::len).collect::<Vec<_>>(),
        x.arrivals.iter().map(|p|[p[0].len(),p[1].len()]).collect::<Vec<_>>(),
        x.states.iter().map(|p|[p[0].len(),p[1].len()]).collect::<Vec<_>>(),
        x.resonators.iter().map(|p|p.as_ref().map(|p|[p[0].len(),p[1].len()])).collect::<Vec<_>>(),x.resonator_phases);
    exact_bytes(out, layout.as_bytes())?;
    for value in values(x) { exact_rat(out, value)?; }
    Ok(())
}

fn run() -> Result<bool, Box<dyn Error>> {
    let args = std::env::args().collect::<Vec<_>>();
    require(args.len()==4, "usage: full29-profile RAW_S16_PATH FRAGMENT_OFFSET_SAMPLES THREADS")?;
    let offset: u64 = args[2].parse()?;
    let threads: usize = args[3].parse()?;
    require(threads>0, "declared native thread budget is positive")?;
    rayon::ThreadPoolBuilder::new().num_threads(threads).build_global()?;
    let started = Instant::now();
    require(size_of::<Rat>()==64 && size_of::<BigInt>()==32,"measured native body sizes for allocation model")?;
    println!("profile source_pin={SOURCE_PIN} library_snapshot=finite-contact-error-v25 samples=64 words=32 full_ticks_per_word=2 fragment_offset_samples={offset} threads={threads} deadline_ms=300000 reservation_bytes=8589934592 projection_ns={PROJECTION_NS} unit_upper_ns={UNIT_UPPER_NS} model_scope=preflight_derived_finite_body_series sizeof_rat={} sizeof_bigint={} sizeof_vec_rat={}",
        size_of::<Rat>(),size_of::<BigInt>(),size_of::<Vec<Rat>>());
    flush()?;

    let stage = Instant::now();
    let (census_field,census_theta,_,_) = bank_owner::joined_text_field_with(12,0,29,0,true,true);
    let theta_bits = census_theta.exact_bits();
    let census_ns = stage.elapsed().as_nanos();
    let stage = Instant::now();
    let (field,theta,audio,_) = bank_owner::joined_text_field_with(12,theta_bits,29,0,true,true);
    require(field==census_field && theta.exact_bits()==theta_bits,
        "founding reconstruction preserves declared field and exact census")?;
    require(theta.describe_physics()==census_theta.describe_physics()
        && theta.bits_by_locus()==census_theta.bits_by_locus(), "identical founding material census")?;
    let reconstruction_ns = stage.elapsed().as_nanos();
    drop(census_theta); drop(census_field);
    require(field.rings().iter().map(|r| r.width()).collect::<Vec<_>>() == [4,58,4], "full29 physical widths")?;
    require(field.alphabet()==29 && field.contacts().iter().all(|c| c.width()==4), "full29 alphabet/contact width")?;
    let lattice = field.word_lattice().ok_or_else(|| invalid("this profile requires the actual lattice Word"))?;
    require((lattice.target_exponent(),lattice.chart_exponent(),lattice.transient_exponent()) == (16,32,11),
        "finite bound requires actual Dc16/Lc32/Lw11")?;
    require(field.step()==&integer(1), "finite bound requires native h1")?;
    let current = Current::at_rest(&field);
    let stage = Instant::now();
    let mut charts = Charts::new();
    let mut prepared = PreparedOperands::new();
    let (operands,preparation) = prepared.prepare(&field,&theta,&current,&mut charts,
        Some(PreparedRecording {ring:audio,coordinate:0,lattice:Some(Lattice::new(32))}))?;
    let prepare_ns = stage.elapsed().as_nanos();
    for (index,ring) in operands.rings().iter().enumerate() {
        let identity = ExactRatMatrix::identity(ring.width())?;
        require(ring.passive()==&identity.scaled(&rat(-1,4))
            && ring.contrast().entries().iter().all(Zero::is_zero), "unchanged founding ring material")?;
        let solve = ring.solve()?;
        let reading = ring.chart().ok_or_else(|| invalid("executed ring chart required"))?;
        require(reading.certificate <= lattice.target() && norm(&solve)<=integer(8)
            && dyadic(solve.entries().iter().cloned(),32), "executed ring norm/denominator/certificate preflight")?;
        let weights = operands.weights(index);
        require(weights.iter().all(|w| !w.is_negative()) && weights.iter().sum::<Rat>()==integer(1)
            && dyadic(weights.iter().cloned(),32), "actual executed participation weights")?;
        let conductances=operands.incident(index).iter()
            .map(|&contact| operands.contacts()[contact].conductance()).collect::<Vec<_>>();
        let (native_executed,native_exact,native_certificate)=junction_weights(
            ring.admittance(),&conductances,Some(&lattice.chart()))?;
        require(weights==native_executed.as_slice()
            && operands.exact_weights(index)==native_exact.as_slice()
            && operands.junction_certificate(index)==&native_certificate,
            "actual participation vector is storage then incident contacts; no exterior omitted weight")?;
        let (weight_n,weight_d,weight_bits,weight_count)=widths(weights);
        println!("participation ring={index} storage_weight={} incident_contacts={} sum=1 coefficient_lattice_exponent=32 transient_lattice_exponent=11 numerator_max_bits={weight_n} denominator_max_bits={weight_d} logical_bits={weight_bits} entries={weight_count} executed_minus_exact_l1={native_certificate}",
            weights[0],conductances.len());
        let (n,d,b,c)=widths(solve.entries());
        println!("coefficient ring={index} norm_inf={} numerator_max_bits={n} denominator_max_bits={d} logical_bits={b} entries={c} certificate={} chart_steps={} chart_start={:?}",
            norm(&solve),reading.certificate,reading.steps,reading.start);
    }
    for (index,contact) in operands.contacts().iter().enumerate() {
        let identity = ExactRatMatrix::identity(contact.width())?;
        let (c,k,d)=contact.forms();
        require(c==&identity && k==&identity.scaled(&rat(1,4)) && d==k
            && contact.conductance()==&integer(2), "finite bound requires unchanged founding contacts")?;
        require([theta.contact_storage(index),theta.contact_stiffness(index),theta.contact_dissipation(index)]
            .iter().all(|factor|norm(factor)<=integer(1) && dyadic(factor.entries().iter().cloned(),1)),
            "actual raw contact factor magnitude/dyadic forcing preflight")?;
        let solve=contact.solve()?;
        let reading=contact.chart().ok_or_else(|| invalid("executed contact chart required"))?;
        require(reading.certificate<=lattice.target() && norm(&solve)<=integer(1)
            && dyadic(solve.entries().iter().cloned(),32), "executed contact norm/denominator/certificate preflight")?;
        let (n,d,b,c)=widths(solve.entries());
        println!("coefficient contact={index} norm_inf={} numerator_max_bits={n} denominator_max_bits={d} logical_bits={b} entries={c} certificate={} chart_steps={} chart_start={:?}",
            norm(&solve),reading.certificate,reading.steps,reading.start);
    }
    require(operands.resonators().iter().enumerate().all(|(g,r)| r.is_none() || g==audio),
        "the declared recording is the only loaded ring")?;
    let recording_ops=operands.resonators()[audio].as_ref().ok_or_else(|| invalid("recorded resonator absent"))?;
    let identity=ExactRatMatrix::identity(4)?;
    let (c,k,d)=recording_ops.material().forms();
    require(c==&identity && d.entries().iter().all(Zero::is_zero)
        && k==&identity.scaled(k.get(0,0)?) && norm(k)<integer(1)
        && recording_ops.admittance()>&integer(1) && recording_ops.hop()==&integer(1)
        && recording_ops.material().pump().is_none() && recording_ops.schedule().is_none()
        && recording_ops.certificate(0).is_zero(), "actual unpumped exact recording coefficients")?;
    let recording_scalar=integer(2)+recording_ops.admittance().recip()+k.get(0,0)?/integer(2);
    require(recording_ops.operator(0)==&identity.scaled(&recording_scalar)
        && recording_scalar>integer(2), "actual recorded operator has reflected gain bound")?;
    let mut recorded_solve_columns=Vec::new();
    for coordinate in 0..4 {
        let mut basis=vec![Rat::zero();4]; basis[coordinate]=integer(1);
        let image=recording_ops.solve(0,&basis)?;
        require(image.iter().enumerate().all(|(i,x)|
            x==&(if i==coordinate {recording_scalar.recip()} else {Rat::zero()})),
            "actual exact recording inverse coefficient witness")?;
        recorded_solve_columns.extend(image);
    }
    let (record_num,record_den,_,_)=widths(&recorded_solve_columns);
    println!("recording operator_norm={} admittance={} stiffness_norm={} solve_max_numerator_bits={record_num} solve_max_denominator_bits={record_den} lattice_exponent=32 conditional_recording_material_direction=zero pressure_abs_enclosure=[0,1] primal_norm_recurrence=q_next_le_64q_plus_4 J_abs_bound=2^392 J_homogeneous_denominator_divides=2^64 J_forcing_denominator_divides=2^45 J_common_denominator_divides=2^4141",
        recording_ops.operator_norm(0), recording_ops.admittance(),norm(k));
    let stage=Instant::now();
    // The public ordinary opening admits the native empty moment before binding recording.
    // Its chart preparation is counted here separately from the earlier coefficient preflight.
    let cold_moment=SourceMoment::open_with(&field,&current,&theta)?;
    let mut cold_word=Word::open_charted(&field,&theta,&current,&cold_moment,&mut charts)?;
    cold_word.admit_recording(audio,0,Some(Lattice::new(32)))?;
    let cold_carry=cold_word.reception_end()?;
    let cold_recording=cold_word.recording_carry()?;
    require(values(&cold_carry.change).all(Zero::is_zero)
        && cold_carry.ticks==0 && cold_recording.ticks()==0
        && cold_recording.remainders().all().all(Zero::is_zero), "verified cold primal/recording point q0=0")?;
    require(values(&cold_carry.change).count()==160, "actual S160 before movement")?;
    let cold_open_ns=stage.elapsed().as_nanos();
    let mut plan=policy::derive(&operands,&theta,&cold_carry.change,audio,&recorded_solve_columns)?;
    let ratios=plan.ratios; let bits_extra=plan.bits_extra; let model_extra_bytes=plan.model_extra_bytes;
    drop(cold_word); drop(cold_carry); drop(cold_recording); drop(cold_moment);
    drop(operands); drop(prepared); drop(charts);
    let stage=Instant::now();
    let reference=Reference::new(1,theta_bits);
    let resident=reference.mount_with(&field,&current,theta)?;
    let mut medium=PhysicalReceiver::from_resident(&field,resident)?;
    let receiver=field.receivers()[0].clone();
    let mount_ns=stage.elapsed().as_nanos();
    let stage=Instant::now();
    let steps=medium.declared_contact_steps(&receiver)?;
    require(steps==2, "actual receiver declares two full pressure ticks per Word")?;
    let declare_ns=stage.elapsed().as_nanos();
    let entrance=DrivenEntrance::found(&field,1,BoundaryIncidence::declared((1..29).collect())?)?;
    let empty=entrance.admit(&field,&[Vec::new()])?.remove(0);
    let stage=Instant::now();
    let wave=MatchedWave::new(field.ring(audio).admittance().clone(),field.step().clone(),pressures(&args[1],offset)?)?;
    let input_ns=stage.elapsed().as_nanos();
    let (baseline_rss,baseline_hwm)=memory();
    println!("preflight PASS theta_census_bits={theta_bits} B_theta={theta_bits} J_ratios={ratios} J_budget_bits={} J_column_ticks={COLUMN_TICKS} census_ns={census_ns} reconstruction_ns={reconstruction_ns} prepare_ns={prepare_ns} prepare_kind={preparation:?} cold_open_ns={cold_open_ns} mount_ns={mount_ns} declare_ns={declare_ns} input_ns={input_ns} cold_vm_rss_kib={baseline_rss} cold_vm_hwm_kib={baseline_hwm}",theta_bits+bits_extra);
    flush()?;
    let budget=VariationBudget {ratios,bits:theta_bits.checked_add(bits_extra)
        .ok_or_else(|| invalid("exact J allowance overflow"))?,column_ticks:COLUMN_TICKS};
    let bind=RecordingDeclaration {ring:audio,coordinate:0,lattice:Some(Lattice::new(32))};
    // Fixed altered-law projection: max(saved reference unit, four saved codec units).
    // Three additional units cover cold setup/installer/hash+verification; the apparatus remains300s.
    if started.elapsed().as_nanos()>UNIT_UPPER_NS { println!("INCOMPLETE cold_projection_exceeded=true elapsed_ns={}",started.elapsed().as_nanos()); return Ok(false); }
    let centre_path=std::env::var_os("HOLONICS_CENTRE_FILE").ok_or_else(||invalid("private centre output declared"))?;
    let radius_path=std::env::var_os("HOLONICS_RADIUS_FILE").ok_or_else(||invalid("private radius output declared"))?;
    let mut equality=io::BufWriter::new(File::create(centre_path)?);
    let mut radii=io::BufWriter::new(File::create(radius_path)?);
    equality.write_all(b"HolonicsFiniteCenterBoundaryV1\n")?;
    radii.write_all(b"HolonicsFiniteRadiusBoundaryV1\n")?;
    for unit in 0..WORDS {
        let unit_start=Instant::now();
        let receipt=medium.receive_recorded_contact_blind(&empty,&receiver,&wave,unit*steps,
            (unit==0).then_some(bind),(unit==0).then_some(budget))?;
        let native_ns=unit_start.elapsed().as_nanos();
        require(receipt.closes() && receipt.full_ticks==2 && receipt.recording.ticks()==2*(unit+1)
            && receipt.recording.lattice()==Some(Lattice::new(32)),
            "actual complete blind reception/clock closure")?;
        require(medium.constitution().commit()==0 && medium.constitution().exact_bits()==theta_bits,
            "blind calibration changes no constitution")?;
        let mut install_ns=0;
        if unit==0 {
            let stage=Instant::now();
            let exact_columns=medium.resident().held_contact_variation().ok_or_else(||invalid("cold exact J absent"))?.columns();
            let envelopes=policy::actual_envelopes(&plan,&exact_columns,audio)?;
            medium.declare_finite_contact_error_future(rat(1,65536),envelopes)?;
            require(medium.resident().carried()==Some(&receipt.carry)
                && medium.resident().recording()==Some(&receipt.recording),"finite installation preserves primal canonical and recording exactly")?;
            install_ns=stage.elapsed().as_nanos();
            plan.mesh.clear(); plan.state_scales.clear(); plan.raw_units.clear();
            println!("install finite_future=true grain=1/65536 canonical_unchanged=true recording_unchanged=true pressure_ticks_added=0 comparisons=0 publications=0 elapsed_ns={install_ns}");
        }
        let held=medium.resident().held_contact_variation().ok_or_else(|| invalid("retained J absent"))?;
        let reading=held.reading();
        require(reading.parameters==96 && reading.state_coordinates==160 && reading.retained_ratios==ratios
            && reading.column_ticks==96*2*(unit+1) && reading.words==unit+1,
            "actual complete P96/S160/finite92417 work count")?;
        let decoded_columns = held.columns();
        require(decoded_columns.iter().all(|column| column.resonators[audio].iter().flatten().flatten()
            .all(Zero::is_zero)), "immutable recording has zero material direction")?;
        let (n,d,jbits,ratios)=widths(decoded_columns.iter().flat_map(values));
        require(n<=plan.max_num_bits && d<=plan.max_den_bits && ratios==COORDINATE_RATIOS, "derived finite centre width bound")?;
        let decoded_radii=held.column_radii();
        require(decoded_radii.len()==96 && decoded_radii.iter().all(|r|r.len()==160),"complete finite radius layout")?;
        let radius_columns=decoded_columns.iter().zip(&decoded_radii).map(|(c,r)|policy::fill(c,r)).collect::<Vec<_>>();
        require(radius_columns.iter().all(|c|values(c).all(|x|!x.is_negative())
            && c.resonators[audio].iter().flatten().flatten().all(Zero::is_zero)),"nonnegative full error and immutable recording zero fibre")?;
        let (en,ed,ebits,ecount)=widths(decoded_radii.iter().flatten());
        require(en<=plan.max_num_bits && ed<=plan.max_den_bits && ecount==COORDINATE_RATIOS,"derived finite radius width bound")?;
        let ticks=receipt.recording.ticks();
        let primal_max=values(&receipt.carry.change).map(|x|x.abs()).max().unwrap_or_else(Rat::zero);
        require(primal_max<integer(1)*(Rat::from_integer(BigInt::from(1)<<(6*ticks))),
            "actual changing primal fits finite pressure-driven norm enclosure")?;
        let equality_started=Instant::now();
        equality.write_all(&((unit+1) as u64).to_le_bytes())?;
        equality.write_all(&(decoded_columns.len() as u64).to_le_bytes())?;
        for column in decoded_columns.iter() { exact_end(&mut equality,column)?; }
        exact_end(&mut equality,&receipt.carry.change)?;
        equality.write_all(&(receipt.carry.ticks as u64).to_le_bytes())?;
        for x in receipt.carry.conductances.iter().chain(receipt.carry.momenta.iter().flatten()).chain(receipt.carry.resonator_momenta.iter().flatten().flatten()) { exact_rat(&mut equality,x)?; }
        exact_bytes(&mut equality,format!("{:?}",receipt.recording).as_bytes())?;
        radii.write_all(&((unit+1) as u64).to_le_bytes())?;
        radii.write_all(&(radius_columns.len() as u64).to_le_bytes())?;
        for column in &radius_columns { exact_end(&mut radii,column)?; }
        equality.flush()?; radii.flush()?;
        println!("private_stream boundary={} work_ns={} scope=centre_radius_for_oracle_containment",unit+1,equality_started.elapsed().as_nanos());
        let (rss,hwm)=memory();
        let unit_ns=unit_start.elapsed().as_nanos();
        let elapsed_ns=started.elapsed().as_nanos();
        let remaining=WORDS-unit-1;
        let projected_end_ns=elapsed_ns+(remaining as u128)*UNIT_UPPER_NS;
        println!("unit={} samples_consumed={} native_ns={native_ns} install_ns={install_ns} radius_ratios={ecount} radius_bits={ebits} radius_max_numerator_bits={en} radius_max_denominator_bits={ed} measurement_ns={} unit_elapsed_ns={unit_ns} elapsed_ns={elapsed_ns} J_ratios={} J_total_bits={} J_coordinate_bits={jbits} J_max_numerator_bits={n} J_max_denominator_bits={d} J_column_ticks={} recording_ticks={ticks} primal_norm_abs_upper=2^{} VmRSS_kib={rss} VmHWM_kib={hwm} fixed_unit_upper_ns={UNIT_UPPER_NS} projected_end_ns={projected_end_ns}",
            unit+1,ticks,unit_ns-native_ns,reading.retained_ratios,reading.retained_bits,reading.column_ticks,6*ticks);
        flush()?;
        if unit_ns>UNIT_UPPER_NS {
            println!("INCOMPLETE unit_projection_exceeded=true completed_words={} measured_unit_ns={unit_ns} fixed_upper_ns={UNIT_UPPER_NS}",unit+1);
            return Ok(false);
        }
        if projected_end_ns>DEADLINE_NS { println!("TELEMETRY total_projection_exceeds_fixed_guard=true completed_words={}",unit+1); }
        if rss.saturating_mul(1024)>baseline_rss.saturating_mul(1024)+model_extra_bytes {
            println!("TELEMETRY allocation_model_exceeded=true completed_words={} cgroup_guard_unchanged=true",unit+1);
        }
    }
    let (rss,hwm)=memory();
    println!("COMPLETE samples=64 words=32 full_ticks=64 J_column_ticks=6144 material_comparisons=0 publications=0 elapsed_ns={} VmRSS_kib={rss} VmHWM_kib={hwm} claim=finite_differential_blind_apparatus_cost_only_containment_pending",started.elapsed().as_nanos());
    Ok(true)
}

fn main() {
    match run() {
        Ok(true)=>{},
        Ok(false)=>std::process::exit(2),
        Err(error)=>{eprintln!("error calibration {error}");std::process::exit(1);}
    }
}
