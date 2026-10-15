use super::*;

fn assert_parts(actual: &Rat, expected: &Rat) {
    assert_eq!((actual.numer(), actual.denom()), (expected.numer(), expected.denom()));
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
