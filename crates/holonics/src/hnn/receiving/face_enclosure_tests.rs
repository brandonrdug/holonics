use super::*;

fn face(real: &[Rat], grain: u64) -> Face {
    let logits = real.iter().flat_map(|x| [x.clone(), Rat::zero()]).collect();
    Face::of_read(&ReceivingRead::of_logits(logits, grain), grain).unwrap()
}

fn term(face: &Face, class: usize) -> crate::ratio::exponentiated::PhaseField {
    let top = face.cells().iter().map(|c| c.carry.clone()).max().unwrap();
    let c = &face.cells()[class];
    CarriedPower::new(&c.carry - top, c.phase, face.grain()).unwrap().value().unwrap()
}

#[test]
fn a_dominant_algebraic_face_keeps_its_exact_normalization_bound() {
    for grain in [2, 3, 16] {
        for reversed in [false, true] {
            // One term is algebraic; the other remains positive but smaller
            // than the independent power boxes' width. A common signed shift
            // leaves the exact normalized face unchanged.
            let dominant = integer(256) + Rat::new(BigInt::one(), BigInt::from(grain));
            for shift in [integer(0), integer(-300)] {
                let mut real = vec![&dominant + &shift, shift.clone()];
                if reversed { real.reverse(); }
                let f = face(&real, grain);
                let class = usize::from(reversed);
                let p = term(&f, class);
                let p_box = p.enclosure().unwrap();
                let z = f.normalizer();
                let z_box = z.enclosure().unwrap();
                assert!(&p_box.upper / &z_box.lower > Rat::one(),
                    "the original independent quotient must exercise upper>1");
                let bounded = face_enclosure(&f, class).unwrap();
                assert_eq!(bounded.upper, Rat::one());
                assert!(bounded.lower > Rat::zero());
                // Independent exact field identities certify BOTH endpoints.
                // At upper=1, Z-P is exactly the other positive carried term.
                assert!(p.minus(&z.scaled(&bounded.lower)).unwrap()
                    .enclosure().unwrap().lower >= Rat::zero());
                assert!(z.scaled(&bounded.upper).minus(&p).unwrap()
                    .enclosure().unwrap().lower >= Rat::zero());
                let mut population = receiving_population();
                let tree = ExactInterval::point(Rat::new(BigInt::one(), BigInt::from(2)));
                let faces = [tree, bounded];
                population.code_of(&faces).unwrap();
                assert!(population.receive(&faces).unwrap().is_empty());
            }
        }
    }
}

#[test]
fn rational_faces_are_unchanged_and_a_single_class_still_contains_one() {
    let f = face(&[Rat::zero(), Rat::zero()], 16);
    for class in 0..2 {
        assert_eq!(face_enclosure(&f, class).unwrap(),
            ExactInterval::point(Rat::new(BigInt::one(), BigInt::from(2))));
    }
    let one = face(&[Rat::new(BigInt::one(), BigInt::from(16))], 16);
    let bounded = face_enclosure(&one, 0).unwrap();
    assert!(bounded.lower <= Rat::one());
    assert_eq!(bounded.upper, Rat::one());
    assert_eq!(one.mass(0).unwrap().as_rational(), Some(&Rat::one()));
}

#[test]
fn arbitrary_bad_port_faces_and_exact_extinction_remain_refusals() {
    let mut population = receiving_population();
    let before = population.clone();
    let bad = [ExactInterval::point(integer(1)),
        ExactInterval::point(Rat::new(BigInt::from(3), BigInt::from(2)))];
    assert!(population.receive(&bad).is_err());
    assert_eq!(population, before);
    let zeros = [ExactInterval::point(Rat::zero()), ExactInterval::point(Rat::zero())];
    assert!(matches!(population.receive(&zeros), Err(PopulationError::Extinct { .. })));
    assert_eq!(population, before);
}
