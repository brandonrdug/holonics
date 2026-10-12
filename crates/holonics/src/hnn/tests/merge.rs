//! **The moment carried through a class merge** (the library endgame record §6, L3; the founding record §5): the
//! counts square `merged(M(x)) = M(π∘x)` when the merge keeps the clock, and the storage square `s′(0) = P s(0)` for a
//! port `E′π = P E` with `P` commuting with the ring's rotation.

use num_traits::{One, Zero};

use super::support::{Draw, contact};
use crate::compression::landmark::context::{BaseMeasure, StopPrior};
use crate::geometry::{RatVec3, screw::ScrewGenerator};
use crate::hnn::constitution::Constitution;
use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
use crate::hnn::field::{ConstitutionRead, CribDeclaration, Current, Field, ReceiverDeclaration};
use crate::hnn::moment::SourceMoment;
use crate::hnn::{FieldDeclaration, HnnError, RingDeclaration};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

fn ring(period: u64, lock: Vec<u64>) -> RingDeclaration {
    RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance: integer(2),
        initial: 0,
    }
}

/// A driver ring of period 7 (lock `{0}`) feeding one source ring of period 6 (lock: every class), alphabet 6, with
/// the declared offsets.
fn merge_field(offsets: Vec<usize>) -> Field {
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(7, vec![0]), ring(6, (0..6).collect())],
            contacts: vec![contact(0, 1, 6, 2)],
            loops: Vec::new(),
            sources: vec![1],
            offsets,
            alphabet: 6,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

/// The passage ingested whole from rest, across its carry-outs: the moment and the Current it reached.
fn ingested(field: &Field, encoded: &Encoded) -> (SourceMoment, Current) {
    let mut current = Current::at_rest(field);
    let mut moment = SourceMoment::open(field, &current);
    let mut rest = encoded.part(0..encoded.len()).unwrap();
    while !rest.is_empty() {
        let taken = moment.ingest(field, &mut current, &rest).unwrap().cells;
        rest = rest.part(taken..rest.len()).unwrap();
    }
    (moment, current)
}

/// `P = I − Σ q qᵀ/(qᵀq)` over an exact orthogonal basis `q` of the span of `vectors` (Gram–Schmidt over ℚ).
fn complement_projection(width: usize, vectors: &[Vec<Rat>]) -> (Vec<Vec<Rat>>, usize) {
    let dot = |x: &[Rat], y: &[Rat]| x.iter().zip(y).fold(Rat::zero(), |sum, (a, b)| sum + a * b);
    let mut basis: Vec<Vec<Rat>> = Vec::new();
    for vector in vectors {
        let mut v = vector.clone();
        for q in &basis {
            let c = dot(&v, q) / dot(q, q);
            for (x, y) in v.iter_mut().zip(q) {
                *x -= &c * y;
            }
        }
        if v.iter().any(|x| !x.is_zero()) {
            basis.push(v);
        }
    }
    let mut p: Vec<Vec<Rat>> = (0..width)
        .map(|i| (0..width).map(|j| if i == j { Rat::one() } else { Rat::zero() }).collect())
        .collect();
    for q in &basis {
        let qq = dot(q, q);
        for i in 0..width {
            for j in 0..width {
                p[i][j] -= &q[i] * &q[j] / &qq;
            }
        }
    }
    (p, basis.len())
}

fn apply(p: &[Vec<Rat>], x: &[Rat]) -> Vec<Rat> {
    p.iter()
        .map(|row| row.iter().zip(x).fold(Rat::zero(), |sum, (a, b)| sum + a * b))
        .collect()
}

/// [implemented-exact; the library endgame record §6, L3] **The moment carries through a class merge by its
/// squares.** Classes 4 → 2 and 5 → 3 merge, a map that keeps the clock (each pair fits the same locks). Asserted,
/// exactly:
/// - the counts square on a field with an offset pair: the merged moment of a drawn 40-label passage `x` equals the
///   moment of `π∘x` on its own Current, offset pairs and held window included;
/// - the storage square on the field's own source port `E`, for the one merge 5 → 3: with `P` the projection off the
///   span of every ring rotation of `E e₅ − E e₃` (so `P` commutes with the rotation; the span's rank is printed and is
///   below the storage's width) and `E′ e_(π(u)) = P E e_u`, the merged moment's open storage at `E′` is `P` times the
///   moment's at `E`, on a nonzero storage. With both pairs merged the two orbits span the whole storage on this
///   port, `P = 0`: a rotation-equivariant merge quotients a difference's whole rotation orbit;
/// - refusals: a merge of class 0 into class 1 (class 0 alone steps the driver ring: the clock would change), and a
///   map outside the alphabet.
#[test]
fn the_moment_carries_through_a_class_merge_by_its_squares() {
    let merge = vec![0, 1, 2, 3, 2, 3];
    let mut draw = Draw::new(2_026_101_170);
    let labels: Vec<usize> = (0..40).map(|_| draw.below(6)).collect();
    let merged_labels: Vec<usize> = labels.iter().map(|&label| merge[label]).collect();

    // The counts square, offset pairs included.
    let paired = merge_field(vec![1]);
    let entrance = DrivenEntrance::found(&paired, 1, BoundaryIncidence::declared((0..6).collect()).unwrap()).unwrap();
    let passages = entrance.admit(&paired, &[labels.clone(), merged_labels.clone()]).unwrap();
    let (moment, current) = ingested(&paired, &passages[0]);
    let (direct, direct_current) = ingested(&paired, &passages[1]);
    assert_eq!(current.lift(), direct_current.lift(), "the merge keeps the clock");
    assert_eq!(moment.merged(&paired, &merge).unwrap(), direct, "merged(M(x)) = M(π∘x)");
    assert!(matches!(moment.merged(&paired, &[1, 1, 2, 3, 4, 5]), Err(HnnError::Unadmitted { .. })));
    assert!(matches!(moment.merged(&paired, &[0, 1, 2, 3, 6, 3]), Err(HnnError::Unadmitted { .. })));

    // The storage square at the source port, for the one merge 5 → 3: two merged pairs' rotation orbits span the
    // whole storage on this port (P = 0, a vacuous square), so the square is read where P removes a proper subspace.
    let merge = vec![0, 1, 2, 3, 4, 3];
    let labels: Vec<usize> = passages[0].classes_read().collect();
    let field = merge_field(Vec::new());
    let entrance = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared((0..6).collect()).unwrap()).unwrap();
    let passage = entrance.admit(&field, &[labels]).unwrap().remove(0);
    let (moment, current) = ingested(&field, &passage);
    let constitution = Constitution::initial(&field, u64::MAX).unwrap();
    let port = constitution.source_port(1).unwrap().clone();
    let width = field.ring(1).width();
    let column = |u: usize| -> Vec<Rat> { (0..width).map(|row| port.get(row, u).unwrap().clone()).collect() };
    let mut differences = Vec::new();
    for (u, v) in [(5, 3)] {
        let difference: Vec<Rat> = column(u).iter().zip(column(v)).map(|(x, y)| x - y).collect();
        for k in 0..field.ring(1).period() {
            differences.push(field.ring(1).rotate(&difference, &num_bigint::BigInt::from(k)));
        }
    }
    let (p, removed) = complement_projection(width, &differences);
    assert!(removed < width, "P is not zero: the merge removes a proper subspace");
    for k in 0..field.ring(1).period() {
        let turned: Vec<Vec<Rat>> = (0..width)
            .map(|j| {
                let mut unit = vec![Rat::zero(); width];
                unit[j] = Rat::one();
                field.ring(1).rotate(&apply(&p, &field.ring(1).rotate(&unit, &num_bigint::BigInt::from(k))), &num_bigint::BigInt::from(-(k as i64)))
            })
            .collect();
        for (j, image) in turned.iter().enumerate() {
            let direct: Vec<Rat> = (0..width).map(|i| p[i][j].clone()).collect();
            assert_eq!(image, &direct, "P commutes with the ring's rotation");
        }
    }
    let projected: Vec<Vec<Rat>> = (0..6).map(|u| apply(&p, &column(u))).collect();
    for u in 0..6 {
        assert_eq!(projected[merge[u]], projected[u], "E′ e_(π(u)) = P E e_u is well defined");
    }
    let rows: Vec<Vec<Rat>> = (0..width).map(|row| (0..6).map(|u| projected[u][row].clone()).collect()).collect();
    let charted = constitution
        .clone()
        .with_ports(1, None, Some(ExactRatMatrix::new(rows).unwrap()), None)
        .unwrap();
    let before = moment.open_storage(&field, &constitution, &current).unwrap();
    let after = moment.merged(&field, &merge).unwrap().open_storage(&field, &charted, &current).unwrap();
    assert_eq!(after[1], apply(&p, &before[1]), "s′(0) = P s(0)");
    assert!(after[1].iter().any(|x| !x.is_zero()), "the square is read on a nonzero storage");
    assert_eq!(after[0], before[0], "a ring outside the sources stays zero");
    println!(
        "L3 merge: counts square at 4→2 and 5→3; storage square at 5→3: ring width {width}; rotated differences {}; removed span rank {removed}; storage before {:?}; after {:?}",
        differences.len(),
        before[1],
        after[1]
    );
}
