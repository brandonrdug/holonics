use super::*;
use holonics::hnn::Lattice;
use holonics::hnn::ring::{ResonatorMaterial, ResonatorOperands, ResonatorRemainders};
use holonics::ratio::rat;

fn matrix(rows: Vec<Vec<Rat>>) -> ExactRatMatrix {
    ExactRatMatrix::new(rows).unwrap()
}

fn reference(
    operator: &ExactRatMatrix,
    mesh: &[Rat],
    radius_mesh: &[Rat],
    center: &[Vec<Rat>],
    radius: &[Vec<Rat>],
    forcing: &[Vec<Rat>],
) -> (Vec<Vec<Rat>>, Vec<Vec<Rat>>) {
    let absolute = matrix(
        operator
            .to_rows()
            .into_iter()
            .map(|row| row.into_iter().map(|x| x.abs()).collect())
            .collect(),
    );
    let mut centers = Vec::new();
    let mut radii = Vec::new();
    for ((c, r), b) in center.iter().zip(radius).zip(forcing) {
        let image = operator.apply(c).unwrap();
        let bound = absolute.apply(r).unwrap();
        let mut next = Vec::new();
        let mut errors = Vec::new();
        for ((((y, b), e), q), qr) in image
            .into_iter()
            .zip(b)
            .zip(bound)
            .zip(mesh)
            .zip(radius_mesh)
        {
            let y = y + b;
            // The existing native quotient owner, rather than a second nearest law.
            let (k, _) = Lattice::new(0).div_rem(&(&y / q));
            let c = Rat::from_integer(k) * q;
            let r = ((e + (&y - &c).abs()) / qr).ceil() * qr;
            next.push(c);
            errors.push(r);
        }
        centers.push(next);
        radii.push(errors);
    }
    (centers, radii)
}

// The actual exact recorded loaded operator on one two-coordinate ring: its
// conditional drive is zero. Columns are read from ResonatorOperands::step,
// the same owner used by CompiledTick; no authored inverse or acoustic mapper.
fn recording_operator() -> (ExactRatMatrix, Vec<Rat>) {
    let h = rat(1, 64);
    let y = Rat::new(BigInt::from(6103515625u64), BigInt::from(136048896u64));
    let k = Rat::new(
        BigInt::from(189720346553892864u64),
        BigInt::from(1490116119384765625u64),
    );
    let identity = ExactRatMatrix::identity(2).unwrap();
    let material = ResonatorMaterial::new(
        identity.clone(),
        identity.scaled(&k),
        ExactRatMatrix::zero(2, 2).unwrap(),
        None,
    )
    .unwrap();
    let ops = ResonatorOperands::at_cut(0, &material, &y, &h, None).unwrap();
    let zero = vec![integer(0); 2];
    let mut images = Vec::new();
    for j in 0..6 {
        let mut u = zero.clone();
        let mut w = zero.clone();
        if (2..4).contains(&j) {
            u[j - 2] = integer(1);
        }
        if j >= 4 {
            w[j - 4] = integer(1);
        }
        let step = ops
            .step(0, &zero, [&u, &w], &ResonatorRemainders::default(), None)
            .unwrap();
        images.push([step.output, step.state[0].clone(), step.state[1].clone()].concat());
    }
    let operator = matrix(
        (0..6)
            .map(|i| (0..6).map(|j| images[j][i].clone()).collect())
            .collect(),
    );
    let q = rat(1, 2048);
    let mesh = vec![
        q.clone(),
        q.clone(),
        &h * &y * &q,
        &h * &y * &q,
        &y * &q,
        &y * &q,
    ];
    (operator, mesh)
}

#[test]
fn actual_recording_mesh_cancels_raw_width_before_row_selection() {
    let (operator, mesh) = recording_operator();
    assert!(operator.get(0, 2).unwrap().numer().magnitude().bits() > 64);
    let raw = rows(&operator, &vec![integer(1); 6]).unwrap();
    let normalized = rows(&operator, &mesh).unwrap();
    assert!(raw.narrow_row.iter().any(|&x| x != 1));
    assert!(
        normalized.narrow_row.iter().all(|&x| x == 1),
        "the source's wave/state decoders narrow its actual row chart without dropping any coordinate"
    );
}

#[test]
fn row_charts_keep_unrelated_denominators_separate() {
    let d = (BigInt::one() << 100usize) + BigInt::from(51);
    let op = matrix(vec![
        vec![rat(1, 8), integer(0)],
        vec![integer(0), Rat::new(BigInt::one(), d)],
    ]);
    let encoded = rows(&op, &[integer(1), integer(1)]).unwrap();
    assert_eq!(encoded.denominator[0].limb[0], 8);
    assert!(encoded.denominator[0].limb[1..].iter().all(|&x| x == 0));
    assert!(encoded.denominator[1].limb[3] != 0);
    assert_eq!(encoded.narrow_row, vec![1, 1]);
}

#[test]
fn nonpositive_mesh_and_out_of_carrier_coefficients_refuse() {
    assert!(matches!(
        counters(&[vec![integer(1)]], &[integer(0)], false),
        Err(ColumnError::Domain(_))
    ));
    assert!(matches!(
        counters(&[vec![integer(1)]], &[integer(-1)], false),
        Err(ColumnError::Domain(_))
    ));

    assert!(rows(&matrix(vec![vec![integer(1)]]), &[integer(0)]).is_err());
    let wide = Rat::from_integer(BigInt::one() << 256usize);
    assert!(matches!(
        rows(&matrix(vec![vec![wide]]), &[integer(1)]),
        Err(ColumnError::Carrier)
    ));
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_recording_operator_matches_native_mesh_law_and_cold_panel() {
    let card = Card::open(0).unwrap();
    let (operator, mesh) = recording_operator();
    let center = (0..4)
        .map(|j| {
            mesh.iter()
                .enumerate()
                .map(|(i, q)| integer((i as i64 - 2) * (j + 1)) * q)
                .collect()
        })
        .collect::<Vec<Vec<_>>>();
    let radius = vec![mesh.clone(); 4];
    let envelope = vec![mesh.iter().map(|q| integer(1 << 20) * q).collect(); 4];
    let mut device = ResidentConditionalColumns::mount(
        &card,
        17u64,
        operator.clone(),
        mesh.clone(),
        mesh.clone(),
        envelope,
        center.clone(),
        radius.clone(),
    )
    .unwrap();
    assert_eq!(device.reading().narrow_rows, 6);
    let mut expected = (center, radius);
    for t in 0..16 {
        let forcing = (0..4)
            .map(|j| {
                mesh.iter()
                    .enumerate()
                    .map(|(i, q)| rat((t as i64 + i as i64 + j as i64) % 7 - 3, 3) * q)
                    .collect()
            })
            .collect::<Vec<Vec<_>>>();
        expected = reference(&operator, &mesh, &mesh, &expected.0, &expected.1, &forcing);
        device.advance(&17, &operator, &forcing).unwrap();
        let got = device.state().unwrap();
        assert_eq!(got.centers(), expected.0);
        assert_eq!(got.radii(), expected.1);
        if t == 7 {
            device =
                ResidentConditionalColumns::restore(&card, 17, operator.clone(), &got).unwrap();
        }
    }
    assert_eq!(device.state().unwrap().ticks(), 16);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_negative_half_ties_and_actual_absolute_map_match() {
    let card = Card::open(0).unwrap();
    let op = matrix(vec![vec![integer(0)]]);
    let mut device = ResidentConditionalColumns::mount(
        &card,
        3,
        op.clone(),
        vec![integer(1)],
        vec![integer(1)],
        vec![vec![integer(10)]; 2],
        vec![vec![integer(0)]; 2],
        vec![vec![integer(0)]; 2],
    )
    .unwrap();
    device
        .advance(&3, &op, &[vec![rat(-1, 2)], vec![rat(1, 2)]])
        .unwrap();
    let state = device.state().unwrap();
    assert_eq!(state.centers(), vec![vec![integer(0)], vec![integer(1)]]);
    assert_eq!(state.radii(), vec![vec![integer(1)]; 2]);

    // Cancellation is retained in T before taking |T|. No absolute factor product.
    let a = matrix(vec![
        vec![integer(1), integer(1)],
        vec![integer(1), integer(1)],
    ]);
    let b = matrix(vec![
        vec![integer(1), integer(-1)],
        vec![integer(0), integer(0)],
    ]);
    let op = b.multiply(&a).unwrap();
    let mut device = ResidentConditionalColumns::mount(
        &card,
        4,
        op.clone(),
        vec![integer(1); 2],
        vec![integer(1); 2],
        vec![vec![integer(0); 2]],
        vec![vec![integer(0); 2]],
        vec![vec![integer(1); 2]],
    );
    assert!(matches!(device, Err(ColumnError::Envelope)));
    device = ResidentConditionalColumns::mount(
        &card,
        4,
        op.clone(),
        vec![integer(1); 2],
        vec![integer(1); 2],
        vec![vec![integer(1); 2]],
        vec![vec![integer(0); 2]],
        vec![vec![integer(1); 2]],
    );
    let mut device = device.unwrap();
    device.advance(&4, &op, &[vec![integer(0); 2]]).unwrap();
    assert_eq!(device.state().unwrap().radii(), vec![vec![integer(0); 2]]);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_wide_product_and_bounded_product_keep_cancellation_exact() {
    let card = Card::open(0).unwrap();
    for bits in [90usize, 140] {
        let coefficient = Rat::from_integer((BigInt::one() << bits) + BigInt::one());
        let op = matrix(vec![
            vec![coefficient.clone(), -coefficient],
            vec![integer(0), integer(1)],
        ]);
        let mut device = ResidentConditionalColumns::mount(
            &card,
            bits,
            op.clone(),
            vec![integer(1); 2],
            vec![integer(1); 2],
            vec![vec![integer(1); 2]],
            vec![vec![integer(1); 2]],
            vec![vec![integer(0); 2]],
        )
        .unwrap();
        if bits == 90 {
            assert_eq!(device.reading().bounded_rows, 1);
        } else {
            assert_eq!(device.reading().limb_rows, 1);
        }
        device.advance(&bits, &op, &[vec![integer(0); 2]]).unwrap();
        assert_eq!(
            device.state().unwrap().centers(),
            vec![vec![integer(0), integer(1)]]
        );
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_refusal_is_whole_panel_atomic_and_stale_operator_is_held() {
    let card = Card::open(0).unwrap();
    let op = matrix(vec![
        vec![integer(1), integer(0)],
        vec![integer(0), integer(1)],
    ]);
    let mut device = ResidentConditionalColumns::mount(
        &card,
        9,
        op.clone(),
        vec![integer(1); 2],
        vec![integer(1); 2],
        vec![vec![integer(0); 2]; 2],
        vec![vec![integer(0); 2]; 2],
        vec![vec![integer(0); 2]; 2],
    )
    .unwrap();
    let before = device.state().unwrap();
    assert!(matches!(
        device.advance(&9, &op, &[vec![integer(1); 2], vec![integer(1), rat(1, 2)]]),
        Err(ColumnError::Envelope)
    ));
    assert_eq!(device.state().unwrap(), before);
    assert!(matches!(
        device.advance(&10, &op, &vec![vec![integer(0); 2]; 2]),
        Err(ColumnError::StaleOperator)
    ));
    assert_eq!(device.state().unwrap(), before);

    let huge = Rat::from_integer(BigInt::one() << 256usize);
    assert!(matches!(
        device.advance(&9, &op, &[vec![huge, integer(0)], vec![integer(0); 2]]),
        Err(ColumnError::Carrier)
    ));
    assert_eq!(device.state().unwrap(), before);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_distinct_center_radius_meshes_preserve_the_native_quotients() {
    let card = Card::open(0).unwrap();
    let op = matrix(vec![
        vec![rat(1, 3), rat(-2, 5)],
        vec![rat(3, 7), rat(1, 2)],
    ]);
    let qc = vec![rat(1, 8), rat(3, 16)];
    let qr = vec![rat(1, 32), rat(1, 64)];
    let center = vec![vec![rat(-3, 8), rat(9, 16)], vec![rat(5, 8), rat(-3, 16)]];
    let radius = vec![vec![rat(1, 32), rat(1, 64)]; 2];
    let mut device = ResidentConditionalColumns::mount(
        &card,
        23,
        op.clone(),
        qc.clone(),
        qr.clone(),
        vec![vec![integer(16); 2]; 2],
        center.clone(),
        radius.clone(),
    )
    .unwrap();
    let mut expected = (center, radius);
    for tick in 0..8 {
        let forcing = vec![
            vec![rat(tick - 4, 13), rat(2 - tick, 11)],
            vec![rat(1, 17), rat(-1, 19)],
        ];
        expected = reference(&op, &qc, &qr, &expected.0, &expected.1, &forcing);
        device.advance(&23, &op, &forcing).unwrap();
        let state = device.state().unwrap();
        assert_eq!(state.centers(), expected.0);
        assert_eq!(state.radii(), expected.1);
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_uncertain_commit_is_unavailable_until_explicit_numeric_restore() {
    let card = Card::open(0).unwrap();
    let op = ExactRatMatrix::identity(1).unwrap();
    let mut device = ResidentConditionalColumns::mount(
        &card,
        31,
        op.clone(),
        vec![integer(1)],
        vec![rat(1, 8)],
        vec![vec![integer(1)]],
        vec![vec![integer(0)]],
        vec![vec![integer(0)]],
    )
    .unwrap();
    let known = device.state().unwrap();
    let force = vec![vec![integer(1)]];
    // Execute the actual COMMIT, then inject failure at its acknowledgement seam.
    // This specifically tests that the old tick cannot certify the advanced values.
    let error = device.advance_with_ack(&31, &op, &force, |panel| {
        panel.card.synchronize()?;
        Err(ColumnError::Device(DeviceError::Status {
            status: u32::MAX,
        }))
    });
    assert!(matches!(error, Err(ColumnError::Device(_))));
    assert!(!device.is_available());
    assert!(matches!(device.state(), Err(ColumnError::Unavailable)));
    assert!(matches!(
        device.advance(&31, &op, &force),
        Err(ColumnError::Unavailable)
    ));
    let mut restored = ResidentConditionalColumns::restore(&card, 31, op.clone(), &known).unwrap();
    assert!(restored.is_available());
    restored.advance(&31, &op, &force).unwrap();
    let state = restored.state().unwrap();
    assert_eq!(state.centers(), force);
    assert_eq!(state.ticks(), 1);
}
