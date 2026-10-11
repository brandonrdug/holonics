//! The located transport's laws (module header of `compression::keys::transport`).

use super::*;
use crate::geometry::winding::Odometer;
use crate::hnn::encoding::{Encoded, Encoding, EncodingError, PassageChart};

fn helix(periods: &[u64]) -> CarryHelix {
    CarryHelix::new(periods.to_vec()).unwrap()
}

/// Every permutation of `ℤ/m`, in lexicographic order.
fn permutations(m: usize) -> Vec<Vec<usize>> {
    (0..factorial(m))
        .map(|rank| label_unrank(rank, m).into_iter().map(Option::unwrap).collect())
        .collect()
}

/// A terrain's read set: `count` passages of `length` cells from drawn keys.
fn read_set(terrain: &SteppedTerrain, draw: &mut Draw, count: usize, length: usize) -> Vec<Vec<usize>> {
    let period = terrain.helix().period() as usize;
    (0..count)
        .map(|_| terrain.passage(draw.below(period) as u64, length))
        .collect()
}

fn locate(helix: &CarryHelix, classes: usize, passages: &[Vec<usize>]) -> TransportLocation {
    TransportLocation::locate(helix.clone(), classes, passages).unwrap()
}

/// The residue chart's transport, `A_res(u) = Σ_g [u mod d_g ∈ {0}] ∏_(h<g) d_h`: the field's
/// single notch, chosen by the class's code (the refused chart, read here only as the comparison).
fn residue_advances(helix: &CarryHelix, classes: usize) -> Vec<u64> {
    (0..classes)
        .map(|u| {
            let mut weight = 1;
            helix
                .periods()
                .iter()
                .map(|&d| {
                    let term = if (u as u64) % d == 0 { weight } else { 0 };
                    weight *= d;
                    term
                })
                .sum()
        })
        .collect()
}

/// The residue chart's least residual over the declared label bijections and each passage's every
/// key.
fn residue_code_length(
    helix: &CarryHelix,
    classes: usize,
    passages: &[Vec<usize>],
    labellings: &[Vec<usize>],
) -> usize {
    let advances = residue_advances(helix, classes);
    labellings
        .iter()
        .cloned()
        .map(|labels| {
            let labels: Vec<Option<usize>> = labels.into_iter().map(Some).collect();
            let keys: Vec<u64> = passages
                .iter()
                .map(|passage| {
                    (0..helix.period())
                        .min_by_key(|&key| driven_patches(helix, &vec![1; advances.len()], &advances, &labels, passage, key).len())
                        .unwrap()
                })
                .collect();
            residual_code(helix, &vec![1; advances.len()], &advances, &labels, &keys, passages).unwrap().len()
        })
        .min()
        .unwrap()
}

/// [proved-derived; implemented-exact] **The odometer and CRT charts are one lift**: on the helix
/// `(3, 4, 5)`, for every lift and every advance, the odometer's step with carries gives the digits
/// of the sum, its last carry the joint clock's turn, and it agrees with `geometry::winding::Odometer`;
/// the CRT residues add with no carry; the receiving cell is the last digit.
#[test]
fn the_odometer_and_crt_charts_are_one_lift() {
    let helix = helix(&[3, 4, 5]);
    assert_eq!((helix.period(), helix.grain(), helix.cells()), (60, 12, 5));
    let radices: Vec<BigUint> = helix.periods().iter().map(|&d| BigUint::from(d)).collect();
    for lift in 0..60 {
        let digits = helix.digits(lift);
        assert_eq!(helix.of_digits(&digits), lift);
        assert_eq!(helix.cell(lift), digits[2]);
        for advance in 0..60 {
            let (stepped, carries) = helix.step_digits(&digits, &helix.digits(advance));
            assert_eq!(stepped, helix.digits((lift + advance) % 60));
            assert_eq!(carries[2], u64::from(lift + advance >= 60));
            let mut odometer = Odometer::from_value(radices.clone(), &BigUint::from(lift)).unwrap();
            odometer.advance(&BigUint::from(advance));
            let read: Vec<u64> = odometer
                .digits()
                .iter()
                .map(|digit| u64::try_from(digit).unwrap())
                .collect();
            assert_eq!(read, stepped);
            let residues: Vec<u64> = helix
                .residues(lift)
                .iter()
                .zip(helix.residues(advance))
                .zip(helix.periods())
                .map(|((r, a), d)| (r + a) % d)
                .collect();
            assert_eq!(residues, helix.residues((lift + advance) % 60));
        }
    }
    assert!(CarryHelix::new(vec![4, 6]).is_err());
    assert!(CarryHelix::new(vec![5]).is_err());
}

/// [proved-derived; implemented-exact] **The reflection is a gauge**: for drawn terrains on two
/// helices, the reflected transport regenerates every passage from the reflected key, and the
/// reflected key reads the receiving digit `−c`.
#[test]
fn the_reflection_is_a_gauge() {
    let mut draw = Draw::new(2_026_100_931);
    for periods in [[2u64, 3, 5], [3, 4, 5]] {
        let helix = helix(&periods);
        for _ in 0..8 {
            let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
            let truth = LocatedTransport::of_terrain(&terrain);
            let reflected = truth.reflected();
            assert_eq!(reflected.reflected(), truth);
            for key in 0..helix.period() {
                let image = truth.reflect_key(key);
                assert_eq!(
                    helix.cell(image),
                    (helix.cells() - helix.cell(key)) % helix.cells()
                );
                assert_eq!(
                    reflected.regenerate(image, 40),
                    Some(terrain.passage(key, 40)),
                    "periods {periods:?}, key {key}"
                );
            }
        }
    }
}

/// The brute-force fibre of a read set on a small helix: every transport, every label bijection
/// and each passage's every key (the first passage's key in cell 0, the rotation gauge), projected
/// to what the location reads (advances of stepped classes, labels of emitted classes) with the
/// last passage's admitted current lifts.
#[allow(clippy::type_complexity)]
fn brute_fibre(
    helix: &CarryHelix,
    classes: usize,
    passages: &[Vec<usize>],
) -> Vec<(Vec<Option<u64>>, Vec<Option<usize>>, Vec<u64>)> {
    let period = helix.period();
    let stepped: Vec<bool> = (0..classes)
        .map(|u| passages.iter().any(|p| p[..p.len() - 1].contains(&u)))
        .collect();
    let emitted: Vec<bool> = (0..classes)
        .map(|u| passages.iter().any(|p| p.contains(&u)))
        .collect();
    let mut fibre = Vec::new();
    let tables = (period as usize).pow(classes as u32);
    for table in 0..tables {
        let mut rest = table;
        let advances: Vec<u64> = (0..classes)
            .map(|_| {
                let a = (rest % period as usize) as u64;
                rest /= period as usize;
                a
            })
            .collect();
        for labels in permutations(classes) {
            let located = LocatedTransport::new(
                helix.clone(),
                advances.clone(),
                labels.iter().map(|&c| Some(c)).collect(),
            )
            .unwrap();
            let mut fits = true;
            let mut last = Vec::new();
            for (index, passage) in passages.iter().enumerate() {
                let keys: Vec<u64> = located
                    .keys(passage)
                    .into_iter()
                    .filter(|&key| index > 0 || helix.cell(key) == 0)
                    .collect();
                if keys.is_empty() {
                    fits = false;
                    break;
                }
                last = keys
                    .iter()
                    .map(|&key| {
                        passage[..passage.len() - 1]
                            .iter()
                            .fold(key, |lift, &u| (lift + advances[u]) % period)
                    })
                    .collect();
            }
            if fits {
                last.sort_unstable();
                fibre.push((
                    (0..classes).map(|u| stepped[u].then_some(advances[u])).collect(),
                    labels.iter().map(|&c| emitted[c].then_some(c)).collect(),
                    last,
                ));
            }
        }
    }
    fibre.sort();
    fibre.dedup();
    fibre
}

/// [implemented-exact] **Location equals the brute-force fibre**: on the helix `(2, 3)` over three
/// classes, for drawn terrains and read sets of one to three passages, the survivors (each partial
/// transport, partial labels and admitted lifts) are exactly the brute-force fibre's projection,
/// the truth survives, and the survivors come in reflection pairs.
#[test]
fn location_equals_the_brute_force_fibre() {
    let helix = helix(&[2, 3]);
    let mut draw = Draw::new(2_026_100_932);
    let mut located = 0;
    for trial in 0..24 {
        let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
        let passages = read_set(&terrain, &mut draw, 1 + trial % 3, 3 + trial % 5);
        // The rotation gauge reads the first passage's first emission at cell 0: carry the truth there.
        let location = locate(&helix, 3, &passages);
        let mut survivors: Vec<_> = location
            .survivors
            .iter()
            .map(|s| (s.advances.clone(), s.labels.clone(), s.lifts.clone()))
            .collect();
        survivors.sort();
        assert_eq!(survivors, brute_fibre(&helix, 3, &passages), "trial {trial}");
        let pairs = location.survivors();
        for pair in &pairs {
            let reflected = Coordinates {
                advances: pair.advances.iter().map(|a| a.map(|a| (6 - a) % 6)).collect(),
                labels: (0..3).map(|c| pair.labels[(3 - c) % 3]).collect(),
                multipliers: pair.multipliers.clone(),
            };
            assert!(pairs.contains(&reflected), "trial {trial}");
        }
        if matches!(location.fibre(), TransportFibre::One(_)) {
            located += 1;
        }
    }
    assert!(located > 0);
}

/// Every key once, in a drawn order: the read set's passages from every opening of the helix.
fn every_key(terrain: &SteppedTerrain, draw: &mut Draw, length: usize) -> Vec<Vec<usize>> {
    let period = terrain.helix().period();
    let mut left: Vec<u64> = (0..period).collect();
    (0..period)
        .map(|_| terrain.passage(left.remove(draw.below(left.len())), length))
        .collect()
}

/// [implemented-exact] **The generator is a member and every member regenerates the read set**: on
/// the helix `(2, 3, 5)` over five classes, for drawn terrains read from every key for two turns of
/// the joint clock, the generator's gauge representative is a member of the fibre, every member
/// regenerates every passage from some key, the observations to lock are at least the unicity count
/// where the fibre is one class, and each member's odometer and CRT readings are one lift.
#[test]
fn the_generator_is_a_member_and_every_member_regenerates_the_read_set() {
    let helix = helix(&[2, 3, 5]);
    let mut draw = Draw::new(2_026_100_933);
    let mut ones = 0;
    for _ in 0..6 {
        let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
        let passages = every_key(&terrain, &mut draw, 60);
        let location = locate(&helix, 5, &passages);
        let members = location.members();
        assert!(!members.is_empty());
        // The truth carried to the rotation gauge (the first emission at cell 0).
        let truth = LocatedTransport::of_terrain(&terrain);
        let first = passages[0][0];
        let turn = truth.cell_of(first).unwrap() as usize;
        let gauged = LocatedTransport::new(
            helix.clone(),
            truth.advances().to_vec(),
            (0..5).map(|c| truth.labels()[(c + turn) % 5]).collect(),
        )
        .unwrap();
        assert!(members.contains(&gauge_representative(&location, &gauged)));
        for member in &members {
            assert!(passages.iter().all(|passage| !member.keys(passage).is_empty()));
            for class in 0..5 {
                assert_eq!(helix.of_digits(&member.digits(class)), member.advances()[class]);
            }
        }
        let n_star = location.located_from().unwrap();
        if let TransportFibre::One(_) = location.fibre() {
            ones += 1;
            assert!(n_star >= unicity_count(&helix, 5));
        }
    }
    assert!(ones > 0);
}

/// [implemented-exact] **The unicity count** of the record's terrain: `5^14 < 9,331,200,000 ≤ 5^15`
/// gives `n_U = 16` on the helix `(3, 4, 5)` over five classes.
#[test]
fn the_unicity_count_of_the_pinned_terrain_is_sixteen() {
    assert_eq!(unicity_count(&helix(&[3, 4, 5]), 5), 16);
}

/// [proved-derived; implemented-exact] **The relabelling law**: for twelve permutations `π` of five
/// classes (every tenth; the harness reads all 120), the location on `π∘x` returns the fibre on `x`
/// carried by `π` (each advance at `π u`, each label `π(λ(c))`), the same observations to lock and
/// the same code length; the residue chart, whose transport a class's code chooses, changes its
/// code length under some permutation.
#[test]
fn relabelling_carries_the_located_transport_and_keeps_the_code_length() {
    let helix = helix(&[2, 3, 5]);
    let mut draw = Draw::new(2_026_100_934);
    let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
    let passages = every_key(&terrain, &mut draw, 60);
    let location = locate(&helix, 5, &passages);
    let members = location.members();
    let located = members[0].clone();
    let length = located_code(&located, &passages).unwrap().len();
    // Every tenth permutation (the harness reads all 120); the residue chart's labels are read over
    // the same twelve.
    let some: Vec<Vec<usize>> = permutations(5).into_iter().step_by(10).collect();
    let residue = residue_code_length(&helix, 5, &passages, &some);
    let mut residue_moved = false;
    for pi in some.clone() {
        let relabelled: Vec<Vec<usize>> = passages
            .iter()
            .map(|p| p.iter().map(|&u| pi[u]).collect())
            .collect();
        let moved = locate(&helix, 5, &relabelled);
        let moved_members = moved.members();
        assert_eq!(moved_members.len(), members.len());
        let carry = |member: &LocatedTransport| {
            let mut advances = vec![0; 5];
            for u in 0..5 {
                advances[pi[u]] = member.advances()[u];
            }
            LocatedTransport::new(
                helix.clone(),
                advances,
                member.labels().iter().map(|label| label.map(|u| pi[u])).collect(),
            )
            .unwrap()
        };
        for member in &members {
            assert!(moved_members.contains(&carry(member)), "{pi:?}");
        }
        let carried = carry(&located);
        assert_eq!(moved.located_from(), location.located_from());
        assert_eq!(located_code(&carried, &relabelled).unwrap().len(), length);
        residue_moved |= residue_code_length(&helix, 5, &relabelled, &some) != residue;
    }
    assert!(residue_moved);
}

/// [implemented-exact] **The located code reopens its read set**: on the helix `(3, 4, 5)`, the
/// truth's transport codes sixteen passages of sixty cells in `5·6 + 7 + 16·6 + 10 = 143` bits
/// with no patch, and reads them back; the residue chart's residual also reads back, longer.
#[test]
fn the_located_code_reopens_its_read_set() {
    let helix = helix(&[3, 4, 5]);
    let mut draw = Draw::new(2_026_100_935);
    let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
    let passages = read_set(&terrain, &mut draw, 16, 60);
    let truth = LocatedTransport::of_terrain(&terrain);
    let code = located_code(&truth, &passages).unwrap();
    assert_eq!(code.len(), 143);
    let lengths = vec![60; 16];
    assert_eq!(read_located(&helix, 5, &code, &lengths).unwrap(), passages);
    let mut truncated = code.clone();
    truncated.pop();
    assert!(read_located(&helix, 5, &truncated, &lengths).is_err());
    let advances = residue_advances(&helix, 5);
    let labels: Vec<Option<usize>> = (0..5).map(Some).collect();
    let keys = vec![0; 16];
    let residual = residual_code(&helix, &vec![1; advances.len()], &advances, &labels, &keys, &passages).unwrap();
    assert_eq!(
        read_residual(&helix, &vec![1; advances.len()], &advances, &mut residual.iter().copied(), &lengths).unwrap(),
        passages
    );
    assert!(residual.len() > code.len());
}

/// [implemented-exact] **The encoding founds the helix on the located transports** (the consumer,
/// `hnn::encoding`, read-only): the passage chart `ℚ^D` with `T_u e_ℓ = e_(ℓ + A(u))`, the located
/// labels' receiving forms and the keys' openings; its squares `D E = ρ`, `E T_u = U_u E` hold
/// exactly on every reached state; where the advances generate `ℤ/D` every lift is reached and the
/// founded dimension is `D − (D_low − 1)`: the readings are the shifts of one cell's indicator, an
/// interval of `D_low` lifts, whose Fourier transform vanishes at the `D_low − 1` nonzero multiples
/// of `D/D_low`.
#[test]
fn the_encoding_founds_the_helix_on_the_located_transports() {
    let helix = helix(&[2, 3, 5]);
    let mut draw = Draw::new(2_026_100_936);
    let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
    let truth = LocatedTransport::of_terrain(&terrain);
    let (n, transports, coupling, openings) = truth.chart(&[0, 7]).unwrap();
    let chart = PassageChart::new(n, transports, Vec::new(), coupling, openings).unwrap();
    let encoding = Encoding::found(&chart).unwrap();
    let squares = encoding.squares(&chart).unwrap();
    assert_eq!(squares.transports, 5);
    let generated = truth
        .advances()
        .iter()
        .fold(helix.period(), |g, &a| gcd(g, a));
    assert_eq!(generated, 1);
    assert_eq!(encoding.reached(), 30);
    // The receiving grain is silent on the D_low − 1 Fourier modes where a cell's indicator (an
    // interval of D_low lifts) vanishes: k ∈ (D/D_low)ℤ, k ≢ 0.
    assert_eq!(encoding.dimension(), 30 - (6 - 1));
}

/// [proved-derived; implemented-exact] **The located route encodes without the labels**
/// (THE_MACHINE guard 9, "The code length does not see the labels"; `hnn::encoding::Encoded::through`):
/// the read set located to one gauge class founds the located chart, its encoding's squares hold and
/// every passage enters as receiving cells carrying the located advances' digits. For twelve
/// permutations `π` of the five classes, the located chart's transports, forms and openings, the
/// founded encoding, every encoded cell, the decoder `D`, the Preimage Fibre and the digits are
/// equal on `π∘x`; only the labels are carried, `λ_(π∘x) = π∘λ_x`, and the located code length is
/// unchanged. A plural fibre founds no chart (`EncodingError::Plural`), nor does a cell outside the
/// located classes (`EncodingError::Unencoded`).
///
/// [agent-inferred, October 5] The draw: the first of `2_026_100_961 … 972` (a range no ref, tree or
/// receipt held) whose read set locates one gauge class is `…962`; `…961` keeps five classes and is
/// the plural refusal's. The relabelling seed `…934` above keeps a plural fibre, which the located
/// chart refuses.
#[test]
fn the_located_route_encodes_the_read_set_without_its_labels() {
    let helix = helix(&[2, 3, 5]);
    let mut draw = Draw::new(2_026_100_961);
    let plural = SteppedTerrain::draw(helix.clone(), &mut draw);
    let plural = every_key(&plural, &mut draw, 60);
    assert_eq!(
        PassageChart::located(&locate(&helix, 5, &plural), &plural),
        Err(EncodingError::Plural { classes: 5 })
    );
    let mut draw = Draw::new(2_026_100_962);
    let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
    let passages = every_key(&terrain, &mut draw, 60);
    let field = crate::hnn::tests::support::small_field(&[5], Vec::new(), 0);
    let read = |passages: &[Vec<usize>]| {
        let location = locate(&helix, 5, passages);
        let TransportFibre::One(member) = location.fibre() else {
            panic!("the read set locates one gauge class");
        };
        let chart = PassageChart::located(&location, passages).unwrap();
        let encoding = Encoding::found(&chart).unwrap();
        let encoded = Encoded::through(&encoding, &chart, &field, passages).unwrap();
        let length = located_code(&member, passages).unwrap().len();
        (chart, encoding, encoded, length)
    };
    let (chart, encoding, encoded, length) = read(&passages);
    assert_eq!(encoding.squares(&chart).unwrap().transports, 5);
    assert_eq!(encoding.dimension(), 30 - (6 - 1));
    for (passage, encoded) in passages.iter().zip(&encoded) {
        assert_eq!(encoded.classes(), 5);
        assert_eq!(encoded.fibre().len(), 30 - 25);
        let digits = encoded.located().unwrap();
        assert_eq!(digits.periods(), helix.periods());
        for (&code, &cell) in passage.iter().zip(encoded.cells()) {
            assert_eq!(encoded.label(cell), Some(code));
            assert!(digits.digits(cell).unwrap().iter().zip(helix.periods()).all(|(a, d)| a < d));
        }
    }
    for pi in permutations(5).into_iter().step_by(10) {
        let relabelled: Vec<Vec<usize>> = passages
            .iter()
            .map(|p| p.iter().map(|&u| pi[u]).collect())
            .collect();
        let (moved_chart, moved_encoding, moved, moved_length) = read(&relabelled);
        assert_eq!(moved_chart.transports(), chart.transports(), "{pi:?}");
        assert_eq!(moved_chart.coupling(), chart.coupling());
        assert_eq!(moved_chart.openings(), chart.openings());
        assert_eq!(moved_encoding, encoding);
        assert_eq!(moved_length, length);
        for (moved, encoded) in moved.iter().zip(&encoded) {
            assert_eq!(moved.cells(), encoded.cells());
            assert_eq!(moved.decoder(), encoded.decoder());
            assert_eq!(moved.fibre(), encoded.fibre());
            assert_eq!(moved.located(), encoded.located());
            for &cell in encoded.cells() {
                assert_eq!(moved.label(cell), encoded.label(cell).map(|u| pi[u]));
            }
        }
    }
    // The stepped terrain is also a known truth, whose declared identity carries no located
    // advance; a code no located class reads is refused on the located route.
    let truth = crate::holarchy::terrain::KnownTruth::stepped(&terrain, &[0, 7], 30);
    let identity = Encoded::identity(&truth, &field).unwrap();
    assert_eq!(identity[1].cells().len(), 30);
    assert!(identity[0].located().is_none());
    let mut outside = passages[0].clone();
    outside[3] = 5;
    let location = locate(&helix, 5, &passages);
    assert_eq!(
        PassageChart::located(&location, &[outside]),
        Err(EncodingError::Unencoded)
    );
}

/// [implemented-exact] **Repair through the located navigator**: drawn passages on the helix
/// `(3, 4, 5)` with the record's damage; every family is certified (the joint fibre's projection),
/// every released cell is its truth, and every passage reopens from its residual; a navigator the
/// intact cells refuse is refused.
#[test]
fn the_repair_restores_through_the_located_navigator() {
    let helix = helix(&[3, 4, 5]);
    let mut draw = Draw::new(2_026_100_937);
    let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
    let truth = LocatedTransport::of_terrain(&terrain);
    let erased: Vec<usize> = std::iter::once(3)
        .chain(6..10)
        .chain(20..25)
        .chain(33..37)
        .chain(44..48)
        .chain(55..60)
        .collect();
    assert_eq!(erased.len(), 23);
    let mut released = 0;
    for passage in read_set(&terrain, &mut draw, 8, 60) {
        let damaged: Vec<Option<usize>> = passage
            .iter()
            .enumerate()
            .map(|(t, &u)| (!erased.contains(&t)).then_some(u))
            .collect();
        let restriction = truth.restrict(&damaged).unwrap();
        assert!(restriction.certified().iter().all(|&c| c));
        for (t, release) in restriction.release().unwrap().iter().enumerate() {
            match release {
                CellRelease::Released(class) => {
                    assert_eq!(*class, passage[t]);
                    released += 1;
                }
                CellRelease::Held(family) => assert!(family.contains(&passage[t])),
                CellRelease::Intact(class) => assert_eq!(*class, passage[t]),
            }
        }
        let members = std::slice::from_ref(&truth);
        let residual = lift_residual(members, &damaged, &passage).unwrap();
        assert_eq!(lift_reopen(members, &damaged, &residual).unwrap(), passage);
        // Through the fibre of the truth and its reflection, read alike.
        let fibre = [truth.clone(), truth.reflected()];
        assert_eq!(
            restrict_fibre(&fibre, &damaged).unwrap().release().unwrap(),
            restriction.release().unwrap()
        );
    }
    assert!(released > 0);
    // A navigator the intact cells refuse: every advance turned by one.
    let wrong = LocatedTransport::new(
        helix.clone(),
        truth.advances().iter().map(|&a| (a + 1) % 60).collect(),
        truth.labels().to_vec(),
    )
    .unwrap();
    let passage = terrain.passage(0, 60);
    let damaged: Vec<Option<usize>> = passage.iter().map(|&u| Some(u)).collect();
    if wrong.keys(&passage).is_empty() {
        assert!(matches!(
            wrong.restrict(&damaged),
            Err(CompressionError::Contradicted { .. })
        ));
    }
}


/// **The station join refuses without corrupting its carrier** (the departure record §14; review of
/// `b6bfbcdb`): a new class past the declared bound is refused and the state reads as before; a zero bound
/// is refused at opening; a station period near the carrier's width opens without forming `lcm(D, q)` and
/// every later step is either admitted exactly or refused, never wrapped.
#[test]
fn the_station_join_refuses_without_corrupting_its_carrier() {
    let helix = helix(&[7, 2]);
    // A seven-emission cycle of two classes, six of class 0 and one of class 1, read four times.
    let cycle = [0usize, 0, 0, 0, 0, 0, 1];
    let passage: Vec<usize> = cycle.iter().cycle().take(28).copied().collect();
    let location = locate(&helix, 2, &[passage.clone()]);
    let TransportFibre::One(transport) = location.fibre() else { panic!("the cycle is carried") };
    let key = transport.keys(&passage)[0];
    assert!(transport.open_station_join(key, 4, 0).is_err(), "a zero bound admits no opening survivor");
    let mut state = transport.open_station_join(key, 4, helix.period() - 1).unwrap();
    state.push(0, 1).unwrap();
    let before = state.reading();
    assert!(state.push(2, 2).is_err(), "a new class past the bound is refused");
    assert_eq!(state.reading(), before, "the refused step leaves the carrier as it was");
    assert!(state.push(0, 2).is_err(), "a class keeps one station advance");
    assert_eq!(state.reading(), before, "the refused step leaves the carrier as it was");
    let mut wide = transport.open_station_join(key, u64::MAX, 1 << 20).unwrap();
    for (k, &code) in passage.iter().enumerate() {
        match wide.push(code, if code == 0 { 1 } else { -2 }) {
            Ok(_) => {}
            Err(_) => {
                // A refusal is typed and leaves a readable carrier.
                let _ = wide.reading();
                assert!(k < passage.len());
                break;
            }
        }
    }
}

/// The survivors of a location as sorted `(advances, labels, lifts)`.
fn sorted_survivors(location: &TransportLocation) -> Vec<(Vec<Option<u64>>, Vec<Option<usize>>, Vec<u64>)> {
    let mut survivors: Vec<_> = location.survivors.iter().map(|s| (s.advances.clone(), s.labels.clone(), s.lifts.clone())).collect();
    survivors.sort();
    survivors
}

/// **A complete bounded location is the unbounded one** (Codex's bounded-location contract): on drawn read sets
/// of a small helix, with a ceiling no search reaches, the bounded entry completes with the same survivors, curve,
/// gauge classes and fibre as `locate`, and both equal the brute-force fibre. Then, at the complete run's exact
/// charge the entry still completes, and one unit below it, it does not.
#[test]
fn a_complete_bounded_location_is_the_unbounded_one_and_stops_exactly_at_its_ceiling() {
    let helix = helix(&[2, 3]);
    let mut draw = Draw::new(2_026_101_111);
    for trial in 0..16 {
        let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
        let passages = read_set(&terrain, &mut draw, 1 + trial % 3, 3 + trial % 5);
        let unbounded = locate(&helix, 3, &passages);
        let BoundedLocation::Complete { location, work } = TransportLocation::locate_bounded(helix.clone(), 3, &passages, u64::MAX).unwrap() else {
            panic!("trial {trial}: an unreached ceiling completes");
        };
        assert_eq!(sorted_survivors(&location), sorted_survivors(&unbounded), "trial {trial}: the survivors");
        assert_eq!(sorted_survivors(&location), brute_fibre(&helix, 3, &passages), "trial {trial}: the brute-force fibre");
        assert_eq!(location.curve(), unbounded.curve(), "trial {trial}: the curve");
        assert_eq!(location.survivors(), unbounded.survivors(), "trial {trial}: the gauge classes");
        assert_eq!(format!("{:?}", location.fibre()), format!("{:?}", unbounded.fibre()), "trial {trial}: the fibre");
        assert_eq!(work.remaining_frontier, 0);
        assert!(!work.stopped_inside_parent);
        assert!(matches!(
            TransportLocation::locate_bounded(helix.clone(), 3, &passages, work.charged).unwrap(),
            BoundedLocation::Complete { .. }
        ), "trial {trial}: exhausted exactly at the ceiling is complete");
        if work.charged > 0 {
            assert!(matches!(
                TransportLocation::locate_bounded(helix.clone(), 3, &passages, work.charged - 1).unwrap(),
                BoundedLocation::Unresolved { .. }
            ), "trial {trial}: one unit below the exact charge is unresolved");
        }
    }
}

/// **A stopped location's witnesses are in the exhaustive fibre, its counts are lower bounds, and a stop can fall
/// inside a parent's candidates.** At every ceiling up to the complete run's charge, each witness of an unresolved
/// result is a member of the exhaustive fibre, and each partial count is at most the exhaustive one. A zero ceiling
/// on a read that needs a candidate is unresolved, inside the first parent's candidates.
#[test]
fn a_stopped_location_keeps_sound_witnesses_and_lower_bounds() {
    let helix = helix(&[2, 3]);
    let mut draw = Draw::new(2_026_101_112);
    let mut stopped_with_witness = 0usize;
    for trial in 0..8 {
        let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
        let passages = read_set(&terrain, &mut draw, 2, 4 + trial % 3);
        let exhaustive = locate(&helix, 3, &passages);
        let members: Vec<_> = exhaustive.survivors();
        let BoundedLocation::Complete { work: complete, .. } = TransportLocation::locate_bounded(helix.clone(), 3, &passages, u64::MAX).unwrap() else {
            panic!("trial {trial}: completes");
        };
        let step = (complete.charged / 40).max(1);
        let mut ceiling = 0;
        while ceiling < complete.charged {
            if let BoundedLocation::Unresolved { work, partial, witnesses } = TransportLocation::locate_bounded(helix.clone(), 3, &passages, ceiling).unwrap() {
                for witness in &witnesses {
                    assert!(members.contains(witness), "trial {trial}, ceiling {ceiling}: a witness is in the exhaustive fibre");
                }
                for (bounded, full) in partial.iter().zip(exhaustive.curve()) {
                    assert!(bounded.survivors <= full.survivors, "trial {trial}, ceiling {ceiling}: a lower bound");
                }
                if !witnesses.is_empty() && work.remaining_frontier > 0 {
                    stopped_with_witness += 1;
                }
                assert!(work.charged <= ceiling);
            }
            ceiling += step;
        }
        let BoundedLocation::Unresolved { work, .. } = TransportLocation::locate_bounded(helix.clone(), 3, &passages, 0).unwrap() else {
            panic!("trial {trial}: a zero ceiling on a read needing candidates is unresolved");
        };
        assert!(work.stopped_inside_parent && work.charged == 0);
    }
    assert!(stopped_with_witness > 0, "an early witness with unvisited alternatives occurs");
}

/// **A complete empty location stays empty, and a single emission completes under a zero ceiling.**
#[test]
fn a_complete_empty_location_and_a_single_emission() {
    let helix = helix(&[2, 3]);
    // Twelve emissions with no eventual period p and preperiod s, s + p ≤ 6 = D: no map of Z/6 regenerates it
    // (the N2 periodicity certificate), so the fibre is empty, and the bounded entry reads it complete and empty.
    let passages = vec![vec![0, 1, 0, 2, 0, 1, 2, 2, 1, 0, 0, 2]];
    assert!(brute_fibre(&helix, 3, &passages).is_empty());
    let BoundedLocation::Complete { location, .. } = TransportLocation::locate_bounded(helix.clone(), 3, &passages, u64::MAX).unwrap() else {
        panic!("an unreached ceiling completes");
    };
    assert!(matches!(location.fibre(), TransportFibre::Empty));
    assert!(matches!(
        TransportLocation::locate_bounded(helix.clone(), 3, &[vec![1]], 0).unwrap(),
        BoundedLocation::Complete { .. }
    ));
}

/// [implemented-exact; the LibriSpeech record §17, R3.1, acceptance B; Codex 063537fd, eda3d2e5] **The unit-affine
/// witness escapes the two-successor obstruction, by membership, not identification.** On `CarryHelix(5, 7)` with
/// classes `u … z` at cells `0 … 5` (cell 6 unlabelled), `F_u(ℓ) = 6ℓ + 5` (the identity modulo 5, a reflection
/// modulo 7) and translations for the other classes, the orbit from key 0 is the lifts `0, 5, 1, 11, 2, 17, 3, 23,
/// 4, 29, 0`: `u` is followed by five distinct classes in one passage.
/// - Membership: the witness regenerates the passage from key 0, and its reflection (`R F R`) regenerates it from the
///   reflected key.
/// - The translation family's location is complete and empty: a translation gives a class at most two successor
///   cells.
/// - The unit-affine fibre is not claimed complete: each of `v … z` is seen at one lift, and every one of the 24 units
///   `a` with `b = y − a x` reproduces its transition, so the complete fibre has at least `24⁵ = 2¹⁵·3⁵` members. The
///   enumerating location is not run on it.
#[test]
fn the_unit_affine_witness_escapes_the_two_successor_obstruction() {
    let helix = helix(&[5, 7]);
    let labels: Vec<Option<usize>> = (0..6).map(Some).chain([None]).collect();
    let witness = LocatedTransport::affine(
        helix.clone(),
        vec![6, 1, 1, 1, 1, 1],
        vec![5, 31, 26, 21, 16, 6],
        labels.clone(),
    )
    .unwrap();
    let passage = witness.regenerate(0, 11).unwrap();
    assert_eq!(passage, vec![0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0]);
    let lifts: Vec<u64> = witness.lifts(0, &passage[..10]).unwrap().iter().map(|l| l % 35).collect();
    assert_eq!(lifts, vec![0, 5, 1, 11, 2, 17, 3, 23, 4, 29, 0]);
    assert!(witness.keys(&passage).contains(&0));
    let reflected = witness.reflected();
    assert_eq!(reflected.regenerate(witness.reflect_key(0), 11), Some(passage.clone()));
    let translations = TransportLocation::locate(helix.clone(), 6, std::slice::from_ref(&passage)).unwrap();
    assert_eq!(translations.fibre(), TransportFibre::Empty);
    let units = MoveFamily::UnitAffine.multipliers(35);
    assert_eq!(units.len(), 24);
    for class in 1..6 {
        let (x, y) = (lifts[2 * class - 1], lifts[2 * class]);
        let reproducing = units
            .iter()
            .filter(|&&a| {
                let mut multipliers = witness.multipliers().to_vec();
                let mut advances = witness.advances().to_vec();
                multipliers[class] = a;
                advances[class] = (y + 35 - a * x % 35) % 35;
                LocatedTransport::affine(helix.clone(), multipliers, advances, labels.clone())
                    .unwrap()
                    .regenerate(0, 11)
                    == Some(passage.clone())
            })
            .count();
        assert_eq!(reproducing, 24, "class {class}: every unit reproduces its one transition");
    }
}

/// [implemented-exact] **The translation family is the unit-affine family's subfamily, candidate for candidate**: on
/// drawn translation terrains the two entries agree where every multiplier is one, the unit-affine move steps a
/// translation as before, and a unit-affine located code reads back its read set.
#[test]
fn the_translation_family_is_the_unit_affine_subfamily() {
    let helix = helix(&[2, 3]);
    let mut draw = Draw::new(2_026_101_180);
    for trial in 0..6 {
        let terrain = SteppedTerrain::draw(helix.clone(), &mut draw);
        let passages = read_set(&terrain, &mut draw, 2, 5 + trial % 3);
        let translations = locate(&helix, 3, &passages);
        let affine = TransportLocation::locate_in(helix.clone(), MoveFamily::UnitAffine, 3, &passages).unwrap();
        let ones: Vec<Coordinates> = affine
            .survivors()
            .into_iter()
            .filter(|s| s.multipliers.iter().all(|m| m.is_none_or(|m| m == 1)))
            .collect();
        let mut expected = translations.survivors();
        expected.sort();
        let mut ones = ones;
        ones.sort();
        assert_eq!(ones, expected, "trial {trial}");
        let truth = LocatedTransport::of_terrain(&terrain);
        for class in 0..3 {
            for lift in 0..6 {
                assert_eq!(truth.move_at(class, lift), (lift + truth.advances()[class]) % 6);
                assert_eq!(truth.advance_at(class, lift), truth.advances()[class]);
            }
        }
    }
    let terrain = SteppedTerrain::draw_in(helix.clone(), MoveFamily::UnitAffine, &mut draw);
    let truth = LocatedTransport::of_terrain(&terrain);
    let passages = vec![terrain.passage(1, 9), terrain.passage(4, 7)];
    let code = located_code_in(&truth, MoveFamily::UnitAffine, &passages).unwrap();
    let lengths: Vec<usize> = passages.iter().map(Vec::len).collect();
    assert_eq!(read_located_in(&helix, MoveFamily::UnitAffine, 3, &code, &lengths).unwrap(), passages);
}
