use super::*;

fn rat(numerator: i64, denominator: i64) -> Rat {
    Rat::new(BigInt::from(numerator), BigInt::from(denominator))
}

#[test]
fn integral_vector_codec_round_trips_mixed_denominators_and_zeros() {
    let values = vec![rat(1, 2), Rat::zero(), rat(-5, 6), rat(7, 15)];
    let encoded = IntegralVector::from_exact(&values);

    assert_eq!(encoded.dimension(), values.len());
    assert!(encoded.denominator() > &BigInt::zero());
    assert_eq!(encoded.decode(), values);
    assert_eq!(
        encoded.stored_bits(),
        Some(
            encoded
                .numerators()
                .iter()
                .map(|n| n.magnitude().bits())
                .sum::<u64>()
                + encoded.denominator().magnitude().bits()
        )
    );

    let zero = IntegralVector::from_exact(&[Rat::zero(), Rat::zero()]);
    assert_eq!(zero.decode(), vec![Rat::zero(), Rat::zero()]);
    assert_eq!(zero.denominator(), &BigInt::one());
}

#[test]
fn integral_parts_require_positive_denominator_and_keep_the_actual_dimension() {
    assert!(IntegralVector::from_parts(vec![1.into()], BigInt::zero()).is_none());
    assert!(IntegralVector::from_parts(vec![1.into()], (-1).into()).is_none());

    let encoded = IntegralVector::from_parts(vec![2.into(), 0.into(), (-3).into()], 6.into())
        .expect("positive denominator");
    assert_eq!(encoded.dimension(), 3);
    assert!(encoded.denominator() > &BigInt::zero());
    assert_eq!(encoded.decode(), vec![rat(1, 3), Rat::zero(), rat(-1, 2)]);
}

#[test]
fn exact_matrix_codec_refuses_ragged_rows_and_preserves_empty_shape() {
    let ragged = vec![vec![rat(1, 2)], vec![rat(1, 3), rat(2, 3)]];
    assert_eq!(
        IntegralMatrix::from_exact_rows(&ragged, 1),
        Err(ExactLinearError::RaggedMatrix)
    );

    let empty = IntegralMatrix::from_exact_rows(&[], 3).expect("valid empty row family");
    assert_eq!((empty.rows, empty.columns), (0, 3));
    assert!(empty.denominator > BigInt::zero());
    assert!(empty.numerators.is_empty());
}

#[test]
fn checked_integral_matrix_image_refuses_wrong_column_extent() {
    let matrix = IntegralMatrix::from_exact_rows(&[vec![rat(1, 2), rat(2, 3)]], 2)
        .expect("well-shaped matrix");
    let wrong = IntegralVector::from_exact(&[Rat::one()]);
    assert_eq!(
        matrix.apply_vector(&wrong),
        Err(ExactLinearError::ShapeMismatch)
    );
}

#[test]
fn affine_integral_decoder_matches_exact_matrix_image_plus_forcing() {
    // Mixed denominators, signs and a zero coefficient force the image and translation to share
    // a denominator before any output ratio is normalized.
    let matrix = IntegralMatrix::from_exact_rows(
        &[vec![rat(1, 2), rat(2, 3)], vec![rat(-3, 4), Rat::zero()]],
        2,
    )
    .expect("well-shaped matrix");
    let input = IntegralVector::from_exact(&[rat(2, 5), rat(-3, 7)]);
    let forcing = IntegralVector::from_exact(&[rat(1, 6), rat(5, 8)]);
    let decoded = matrix
        .apply_affine(&input, &forcing)
        .expect("matching affine extents")
        .decode();

    assert_eq!(decoded, vec![rat(17, 210), rat(13, 40)]);
    assert_eq!(
        matrix.apply_affine(&input, &IntegralVector::from_exact(&[Rat::zero()])),
        Err(ExactLinearError::ShapeMismatch)
    );
}
