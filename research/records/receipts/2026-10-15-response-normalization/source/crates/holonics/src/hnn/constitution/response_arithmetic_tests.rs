use super::*;

fn assert_parts(actual: &Rat, expected: &Rat) {
    assert_eq!((actual.numer(), actual.denom()), (expected.numer(), expected.denom()));
}

// Original pre-correction carried step, retained only as a same-input test oracle.
fn original_carried_entry(lattice: &Lattice, precision: u32, carrier: Carrier,
    entry: &Rat, update: &Rat, staged: Option<Staged>, previous: Option<Rat>) -> CarriedEntry {
    let (staged, applied) = staged.unwrap_or_else(|| (Rat::zero(), BigInt::zero()));
    let previous = previous.unwrap_or_else(Rat::zero);
    if matches!(carrier, Carrier::Factor(_) | Carrier::FactorScale(_)) {
        let moving = update + &staged + previous;
        let (quotient, remainder) = lattice.div_rem(&moving);
        let entry = entry + Rat::new(quotient.clone(), lattice.scale());
        let applied = applied + quotient;
        return CarriedEntry {entry,remainder,staged:(!applied.is_zero()).then_some((Rat::zero(),applied))};
    }
    let exponent = lattice.exponent + precision;
    let mut moving = if staged.is_zero() {update.clone()} else {update + &staged};
    let carried = match dyadic_coordinate(&previous,exponent) {
        Some(q) => q, None => {moving += &previous;BigInt::zero()}
    };
    let (point,residual)=Lattice::new(exponent).div_rem(&moving);
    let (quotient,coordinate)=lattice.div_rem_coordinate(&(point+carried),precision);
    let remainder=Rat::new(coordinate,BigInt::one()<<exponent as usize);
    let entry=entry+Rat::new(quotient.clone(),lattice.scale());
    let applied=applied+quotient;
    CarriedEntry {entry,remainder,staged:(!residual.is_zero()||!applied.is_zero()).then_some((residual,applied))}
}

fn assert_carried_parts(actual: &CarriedEntry, expected: &CarriedEntry) {
    assert_parts(&actual.entry,&expected.entry);
    assert_parts(&actual.remainder,&expected.remainder);
    match (&actual.staged,&expected.staged) {
        (Some((a,q)),Some((b,r))) => {assert_parts(a,b);assert_eq!(q,r);}
        (None,None) => (), _ => panic!("staged presence changed"),
    }
}

#[test]
fn normalization_response_carried_steps_match_original_physical_and_fine_cells() {
    let lattice=Lattice::new(2);
    for carrier in [Carrier::Factor(0),Carrier::FactorScale(1),Carrier::Map,Carrier::Slices,Carrier::Standing] {
        for update in [rat(-9,16),rat(-1,32),rat(1,16),rat(9,16)] {
            for staged in [None,Some((rat(1,512),BigInt::from(-2)))] {
                for previous in [None,Some(rat(3,32)),Some(rat(-1,64)),Some(rat(1,17))] {
                    for entry in [rat(-1,4),Rat::zero(),rat(7,16)] {
                        let old=original_carried_entry(&lattice,3,carrier,&entry,&update,staged.clone(),previous.clone());
                        let new=carried_entry(&lattice,3,carrier,&entry,&update,staged.clone(),previous.clone());
                        assert_carried_parts(&new,&old);
                    }
                }
            }
        }
    }
}

#[test]
fn normalization_response_factor_requested_series_keeps_original_exact_parts() {
    for eta in [Rat::zero(),rat(3,7),rat(-2,11)] {
        for scale in [rat(1,16),Rat::one(),rat(9,5)] {
            let rate=&eta/&scale;
            for g in [rat(-7,13),Rat::zero(),rat(5,6)] {
                assert_parts(&rate_times(&rate,&g),&(&g/&scale*&eta));
            }
        }
    }
}

#[test]
fn normalization_response_wide_factor_carry_matches_current_remainder_cost() {
    let width=119_111usize;
    let d:BigInt=(BigInt::one()<<width)+43;
    let update=Rat::new(&d-3,d.clone());
    let previous=Rat::new(-&d+10,d.clone());
    let lattice=Lattice::new(12);
    let inputs:Vec<_>=(0..8i64).map(|i| (rat(i-4,4096),
        Some((rat(1,8192),BigInt::from(i-3))),Some(previous.clone()))).collect();
    let start=std::time::Instant::now();
    let old:Vec<_>=inputs.iter().map(|(x,s,p)| original_carried_entry(
        &lattice,4,Carrier::Factor(0),x,&update,s.clone(),p.clone())).collect();
    let old_ns=start.elapsed().as_nanos();
    let start=std::time::Instant::now();
    let new:Vec<_>=inputs.iter().map(|(x,s,p)| carried_entry(
        &lattice,4,Carrier::Factor(0),x,&update,s.clone(),p.clone())).collect();
    let new_ns=start.elapsed().as_nanos();
    for (a,b) in new.iter().zip(&old) {assert_carried_parts(a,b);}
    eprintln!("response_normalization_operation kind=FactorCarry synthetic_width={width} count=8 old_ns={old_ns} new_ns={new_ns} canonical_equal=true");
}

fn check(samples: &[Sample], unit: &[Vec<Rat>]) {
    let expected=reference_fisher(samples,unit);
    let actual=receiving_fisher_face(samples,unit);
    match (actual,expected) {
        (Some((a,b,c)),Some((x,y,z))) => {assert_parts(&a,&x);assert_parts(&b,&y);assert_parts(&c,&z);}
        (None,None) => (), _ => panic!("Fisher admission changed"),
    }
    match (odometer_alignment_defect(samples,unit),reference_odometer(samples,unit)) {
        (Some(a),Some(b)) => assert_parts(&a,&b),
        (None,None) => (), _ => panic!("odometer admission changed"),
    }
}

fn samples() -> Vec<Sample> {
    let masses=vec![rat(1,5),rat(2,5),rat(2,5)];
    [rat(1,1),rat(2,1),rat(-1,2),Rat::zero()].into_iter().enumerate().map(|(i,weight)| {
        let mut covector=Vec::new();
        for (class,p) in masses.iter().enumerate() {
            covector.push(if class==1 {Rat::one()-p} else {-p});
            covector.push(if class==1 {rat(3,16)} else {Rat::zero()});
        }
        Sample {weight,feature:vec![rat((i+1) as i64,4),rat(-2,3),Rat::zero(),rat(7,8)],covector,masses:Some(masses.clone())}
    }).collect()
}

#[test]
fn integer_response_receiving_readings_match_phase_signed_and_soft_faces() {
    let unit:Vec<Vec<Rat>>=(0..6).map(|i|(0..4).map(|j|rat((i*3+j) as i64-6,17)).collect()).collect();
    let mut s=samples(); check(&s,&unit);
    s[0].masses=Some(vec![rat(-1,5),rat(3,5),rat(3,5)]); check(&s,&unit);
    check(&[],&unit);
    check(&[Sample {weight:Rat::one(),feature:vec![Rat::one()],covector:vec![Rat::zero(),Rat::zero()],masses:None}],&[vec![rat(2,3)],vec![rat(-5,7)]]);
}

#[test]
fn integer_response_receiving_wide_matched_reference_cost() {
    let bits=54_139usize;
    let common=(BigInt::one()<<bits)+BigInt::from(43);
    let unit:Vec<Vec<Rat>>=(0..6).map(|i|(0..4).map(|j|
        Rat::new((&common>>1254usize)*(BigInt::from(i*3+j)-BigInt::from(6))
            + BigInt::from(i+j),&common<<((i+j)%3))
    ).collect()).collect();
    let s=samples();
    let old=std::time::Instant::now(); let f=reference_fisher(&s,&unit).unwrap(); let o=reference_odometer(&s,&unit).unwrap(); let old_ns=old.elapsed().as_nanos();
    let matrix=IntegralMatrix::from_exact_rows(&unit,4).unwrap();
    let new=std::time::Instant::now(); let actual=receiving_arithmetic(&s,&matrix).unwrap(); let new_ns=new.elapsed().as_nanos();
    assert_parts(&actual.moves,&f.0);assert_parts(&actual.oscillation,&f.1);assert_parts(&actual.alignment,&f.2);assert_parts(actual.odometer.as_ref().unwrap(),&o);
    eprintln!("response_integer_operation kind=FisherOdometer synthetic_width={bits} old_ns={old_ns} new_ns={new_ns} canonical_equal=true");
}

fn reference_fisher(samples: &[Sample], unit: &[Vec<Rat>]) -> Option<(Rat, Rat, Rat)> {
    let (mut curvature, mut oscillation, mut alignment) = (Rat::zero(), Rat::zero(), Rat::zero());
    for sample in samples.iter().filter(|s| !s.weight.is_zero()) {
        let delta: Vec<Rat> = unit
            .iter()
            .map(|row| row.iter().zip(&sample.feature).map(|(d, f)| d * f).sum())
            .collect();
        let real: Vec<&Rat> = delta.iter().step_by(2).collect();
        let imaginary: Vec<&Rat> = delta.iter().skip(1).step_by(2).collect();
        // The covector is the descent `q − p̃`; the masses are the face's own `p̃` where the producer
        // carries them, and `p̃ = q − covector` for the one-hot target otherwise.
        let masses = face_masses(sample)?;
        let mean: Rat = masses.iter().zip(&real).map(|(p, d)| p * *d).sum();
        let second: Rat = masses.iter().zip(&real).map(|(p, d)| p * *d * *d).sum();
        let variance = second - &mean * &mean;
        let phase: Rat = imaginary.iter().map(|d| *d * *d).sum();
        alignment += &sample.weight
            * sample
                .covector
                .iter()
                .zip(&delta)
                .map(|(g, d)| g * d)
                .sum::<Rat>();
        curvature += sample.weight.abs()
            * (Rat::new(BigInt::from(119), BigInt::from(80)) * variance
                + phase / Rat::from_integer(BigInt::from(4)));
        if let (Some(high), Some(low)) = (real.iter().max(), real.iter().min()) {
            oscillation = oscillation.max(*high - *low);
        }
    }
    Some((
        Rat::from_integer(BigInt::from(2)) * curvature,
        oscillation,
        alignment,
    ))
}

fn reference_odometer(samples: &[Sample], unit: &[Vec<Rat>]) -> Option<Rat> {
    let mut defect = Rat::zero();
    for sample in samples.iter().filter(|s| !s.weight.is_zero()) {
        let masses = face_masses(sample)?;
        let delta: Vec<Rat> = unit
            .iter()
            .map(|row| row.iter().zip(&sample.feature).map(|(d, f)| d * f).sum())
            .collect();
        let real: Vec<&Rat> = delta.iter().step_by(2).collect();
        let spread = (0..real.len())
            .map(|s| {
                masses
                    .iter()
                    .zip(&real)
                    .map(|(p, d)| p * (*d - real[s]).abs())
                    .sum::<Rat>()
            })
            .min()?;
        defect += sample.weight.abs() * spread;
    }
    Some(defect / Rat::from_integer(BigInt::from(16)))
}
