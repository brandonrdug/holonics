//! **The periodic cubical complex**: the torus `∏_i ℤ/N_i` of dimension two or three.
//!
//! [definition] A cell is a base vertex `v` and an increasing set `S` of directions, the box
//! `v + [0,1]^S` read modulo the extents; its oriented boundary is the cubical formula of
//! [`super::super::cells`] with every shift taken modulo `N_i`:
//!
//! ```text
//! ∂(v, S) = Σ_{i ∈ S} (−1)^pos(S,i) [ (v + eᵢ, S∖i) − (v, S∖i) ]
//! ```
//!
//! The quotient of the grid's chain complex by the period lattice is a chain map, so `∂∂ = 0`
//! holds on the torus; [`CellComplex::new`] checks it on the built matrices. Vertices carry the
//! pressure, edges the velocity coholon, faces the vorticity `dα = ∂₂ᵀα`, cubes the helicity
//! density.
//!
//! [definition; agent-inferred] **The colour of a cell is a residue.** Every extent is even, so
//! the parity of a coordinate is well defined on the torus. An edge `(v, i)` has the colour
//! `(i, vᵢ mod 2)`, a face `(v, {i, j})` the colour `({i, j}, (vᵢ + vⱼ) mod 2)`. Two edges of one
//! colour share no vertex and two faces of one colour share no edge, so the blocks of one colour
//! are disjoint Holons whose joint motion is their side-by-side motion. The parity is the reason an
//! odd extent is refused ([`FluidError::Extent`]), not a convenience.

use num_traits::Zero;

use crate::geometry::complex::CellComplex;
use crate::physics::wave::{Incidence, Junction};
use crate::ratio::Rat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::dot;

use super::super::FluidError;
use super::super::control_volume::vorticity;

/// The four edges of a face `(v, {i, j})`, `i < j`, in the order bottom `(v, i)`, top
/// `(v + eⱼ, i)`, left `(v, j)`, right `(v + eᵢ, j)`.
pub const FACE_EDGES: usize = 4;

/// [definition] **The face's boundary chain** on its edges in the order of [`FACE_EDGES`]:
/// `∂(v, {i, j}) = right − left − top + bottom`.
pub const FACE_BOUNDARY: [i64; FACE_EDGES] = [1, -1, -1, 1];

/// [definition] **The periodic cubical complex** of the declared even extents.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CubicalTorus {
    extents: Vec<usize>,
    planes: Vec<(usize, usize)>,
    complex: CellComplex,
}

impl CubicalTorus {
    /// [proved-derived; implemented-exact] **Build the torus**: dimension two or three, every
    /// extent even and at least two; [`CellComplex::new`] checks `∂∂ = 0` on the built boundaries.
    pub fn new(extents: Vec<usize>) -> Result<Self, FluidError> {
        if !(2..=3).contains(&extents.len()) {
            return Err(FluidError::Shape {
                what: "torus dimension (two or three)",
                expected: 3,
                found: extents.len(),
            });
        }
        if let Some((direction, extent)) = extents
            .iter()
            .enumerate()
            .find(|(_, n)| **n < 2 || !n.is_multiple_of(2))
        {
            return Err(FluidError::Extent {
                direction,
                extent: *extent,
            });
        }
        let d = extents.len();
        let planes: Vec<(usize, usize)> = (0..d)
            .flat_map(|i| (i + 1..d).map(move |j| (i, j)))
            .collect();
        let mut torus = Self {
            extents,
            planes,
            complex: CellComplex::new(vec![1], Vec::new())?,
        };
        let v = torus.vertices();
        let mut boundaries = Vec::with_capacity(d);
        // ∂₁(v, i) = (v + eᵢ) − v.
        let mut first = vec![vec![Rat::zero(); torus.edges()]; v];
        for e in 0..torus.edges() {
            let (tail, head) = torus.edge_ends(e);
            first[head][e] += Rat::from_integer(1.into());
            first[tail][e] -= Rat::from_integer(1.into());
        }
        boundaries.push(ExactRatMatrix::shaped(v, torus.edges(), first)?);
        // ∂₂(v, {i, j}) = right − left − top + bottom.
        let mut second = vec![vec![Rat::zero(); torus.faces()]; torus.edges()];
        for f in 0..torus.faces() {
            for (edge, sign) in torus.face_edges(f).iter().zip(FACE_BOUNDARY) {
                second[*edge][f] += Rat::from_integer(sign.into());
            }
        }
        boundaries.push(ExactRatMatrix::shaped(
            torus.edges(),
            torus.faces(),
            second,
        )?);
        let mut counts = vec![v, torus.edges(), torus.faces()];
        if d == 3 {
            // ∂₃(v, {0,1,2}) = Σ_i (−1)^i [(v + eᵢ, S∖i) − (v, S∖i)].
            let mut third = vec![vec![Rat::zero(); v]; torus.faces()];
            for cube in 0..v {
                for (i, plane) in [(0, (1, 2)), (1, (0, 2)), (2, (0, 1))] {
                    let sign = if i % 2 == 0 { 1 } else { -1 };
                    let far = torus.face(torus.shift(cube, i, 1), plane)?;
                    let near = torus.face(cube, plane)?;
                    third[far][cube] += Rat::from_integer(sign.into());
                    third[near][cube] -= Rat::from_integer(sign.into());
                }
            }
            boundaries.push(ExactRatMatrix::shaped(torus.faces(), v, third)?);
            counts.push(v);
        }
        torus.complex = CellComplex::new(counts, boundaries)?;
        Ok(torus)
    }

    pub fn extents(&self) -> &[usize] {
        &self.extents
    }

    pub fn dimension(&self) -> usize {
        self.extents.len()
    }

    pub fn complex(&self) -> &CellComplex {
        &self.complex
    }

    pub fn vertices(&self) -> usize {
        self.extents.iter().product()
    }

    pub fn edges(&self) -> usize {
        self.vertices() * self.dimension()
    }

    pub fn faces(&self) -> usize {
        self.vertices() * self.planes.len()
    }

    /// The coordinates of a vertex.
    pub fn coordinates(&self, vertex: usize) -> Vec<usize> {
        let mut rest = vertex;
        self.extents
            .iter()
            .map(|n| {
                let x = rest % n;
                rest /= n;
                x
            })
            .collect()
    }

    /// The vertex of the coordinates, each read modulo its extent.
    pub fn vertex(&self, coordinates: &[usize]) -> usize {
        coordinates
            .iter()
            .zip(&self.extents)
            .rev()
            .fold(0, |index, (x, n)| index * n + x % n)
    }

    /// The vertex `v + k eᵢ` (`k` may be negative), modulo the extent.
    pub fn shift(&self, vertex: usize, direction: usize, steps: i64) -> usize {
        let mut x = self.coordinates(vertex);
        let n = self.extents[direction] as i64;
        x[direction] = (x[direction] as i64 + steps).rem_euclid(n) as usize;
        self.vertex(&x)
    }

    /// The edge `(v, i)`.
    pub fn edge(&self, vertex: usize, direction: usize) -> usize {
        vertex * self.dimension() + direction
    }

    /// The direction of an edge.
    pub fn edge_direction(&self, edge: usize) -> usize {
        edge % self.dimension()
    }

    /// An edge's tail `v` and head `v + eᵢ`.
    pub fn edge_ends(&self, edge: usize) -> (usize, usize) {
        let (vertex, direction) = (edge / self.dimension(), self.edge_direction(edge));
        (vertex, self.shift(vertex, direction, 1))
    }

    /// The face `(v, plane)`.
    pub fn face(&self, vertex: usize, plane: (usize, usize)) -> Result<usize, FluidError> {
        let index = self
            .planes
            .iter()
            .position(|p| *p == plane)
            .ok_or(FluidError::Directions)?;
        Ok(vertex * self.planes.len() + index)
    }

    /// A face's base vertex and plane.
    pub fn face_base(&self, face: usize) -> (usize, (usize, usize)) {
        (
            face / self.planes.len(),
            self.planes[face % self.planes.len()],
        )
    }

    /// A face's edges in the order bottom, top, left, right ([`FACE_EDGES`]).
    pub fn face_edges(&self, face: usize) -> [usize; FACE_EDGES] {
        let (v, (i, j)) = self.face_base(face);
        [
            self.edge(v, i),
            self.edge(self.shift(v, j, 1), i),
            self.edge(v, j),
            self.edge(self.shift(v, i, 1), j),
        ]
    }

    /// [definition] **The edge colours**: for each direction `i` and parity `p`, the edges
    /// `(v, i)` with `vᵢ ≡ p (mod 2)`, which share no vertex.
    pub fn edge_colours(&self) -> Vec<Vec<usize>> {
        (0..self.dimension())
            .flat_map(|i| (0..2).map(move |p| (i, p)))
            .map(|(i, p)| {
                (0..self.vertices())
                    .filter(|v| self.coordinates(*v)[i] % 2 == p)
                    .map(|v| self.edge(v, i))
                    .collect()
            })
            .collect()
    }

    /// [definition] **The face colours**: for each plane `{i, j}` and parity `p`, the faces
    /// `(v, {i, j})` with `vᵢ + vⱼ ≡ p (mod 2)`, which share no edge.
    pub fn face_colours(&self) -> Vec<Vec<usize>> {
        let mut colours = Vec::with_capacity(2 * self.planes.len());
        for (index, (i, j)) in self.planes.iter().enumerate() {
            for p in 0..2 {
                colours.push(
                    (0..self.vertices())
                        .filter(|v| {
                            let x = self.coordinates(*v);
                            (x[*i] + x[*j]) % 2 == p
                        })
                        .map(|v| v * self.planes.len() + index)
                        .collect(),
                );
            }
        }
        colours
    }

    /// [definition] **The 1-skeleton as the wave chain's supplied operator**, repeated `fibre`
    /// times side by side: junction `e + k·E` runs from vertex `tail + k·V` to `head + k·V`, so
    /// its drop is `d = ∂₁ᵀ` and its net inflow `∂₁` on each component.
    pub fn incidence(&self, fibre: usize) -> Result<Incidence, FluidError> {
        let (v, e) = (self.vertices(), self.edges());
        let junctions = (0..fibre)
            .flat_map(|k| (0..e).map(move |edge| (k, edge)))
            .map(|(k, edge)| {
                let (tail, head) = self.edge_ends(edge);
                Junction {
                    from: tail + k * v,
                    to: head + k * v,
                }
            })
            .collect();
        Ok(Incidence::new(fibre * v, junctions)?)
    }

    /// The graph distance of two vertices on the torus: `Σ_i min(|xᵢ − yᵢ|, Nᵢ − |xᵢ − yᵢ|)`.
    pub fn distance(&self, a: usize, b: usize) -> usize {
        self.coordinates(a)
            .iter()
            .zip(self.coordinates(b))
            .zip(&self.extents)
            .map(|((x, y), n)| {
                let gap = x.abs_diff(y);
                gap.min(n - gap)
            })
            .sum()
    }

    /// [definition; agent-inferred] **The helicity** `⟨α, dα⟩ = Σ_cubes (α ⌣ dα)` through the
    /// cubical cup product (the front-face/back-face diagonal with its shuffle sign):
    ///
    /// ```text
    /// (α ⌣ β)(v, {0,1,2}) = α(v,0) β(v+e₀,{1,2}) − α(v,1) β(v+e₁,{0,2}) + α(v,2) β(v+e₂,{0,1})
    /// ```
    ///
    /// It is this complex's own discrete pairing of a 1-cochain with a 2-cochain; it is not the
    /// linking reading of a crossing population (`fluid.helicity-linking`), which it does not
    /// consume. Refused off three dimensions.
    pub fn helicity(&self, velocity: &[Rat]) -> Result<Rat, FluidError> {
        check(self.edges(), velocity.len())?;
        let faces = vorticity(&self.complex, velocity)?;
        self.cup_one_two(velocity, &faces)
    }

    /// `Σ_cubes (α ⌣ β)` for a 1-cochain `α` and a 2-cochain `β`.
    pub fn cup_one_two(&self, one: &[Rat], two: &[Rat]) -> Result<Rat, FluidError> {
        self.three_dimensional()?;
        check(self.edges(), one.len())?;
        check(self.faces(), two.len())?;
        let mut sum = Rat::zero();
        for v in 0..self.vertices() {
            for (i, plane, sign) in [(0, (1, 2), 1), (1, (0, 2), -1), (2, (0, 1), 1)] {
                let term = &one[self.edge(v, i)] * &two[self.face(self.shift(v, i, 1), plane)?];
                if sign > 0 {
                    sum += term;
                } else {
                    sum -= term;
                }
            }
        }
        Ok(sum)
    }

    /// `Σ_cubes (β ⌣ α)` for a 2-cochain `β` and a 1-cochain `α`: the back faces after the
    /// front planes, `β(v,{0,1}) α(v+e₀+e₁,2) − β(v,{0,2}) α(v+e₀+e₂,1) + β(v,{1,2}) α(v+e₁+e₂,0)`.
    pub fn cup_two_one(&self, two: &[Rat], one: &[Rat]) -> Result<Rat, FluidError> {
        self.three_dimensional()?;
        check(self.edges(), one.len())?;
        check(self.faces(), two.len())?;
        let mut sum = Rat::zero();
        for v in 0..self.vertices() {
            for (plane, rest, sign) in [((0, 1), 2, 1), ((0, 2), 1, -1), ((1, 2), 0, 1)] {
                let far = self.shift(self.shift(v, plane.0, 1), plane.1, 1);
                let term = &two[self.face(v, plane)?] * &one[self.edge(far, rest)];
                if sign > 0 {
                    sum += term;
                } else {
                    sum -= term;
                }
            }
        }
        Ok(sum)
    }

    fn three_dimensional(&self) -> Result<(), FluidError> {
        if self.dimension() == 3 {
            Ok(())
        } else {
            Err(FluidError::Shape {
                what: "a torus for the helicity pairing (dimension three)",
                expected: 3,
                found: self.dimension(),
            })
        }
    }
}

/// `⟨α, ∂F⟩` on one face: [`super::super::control_volume::circulation`] read on the face's own
/// four edges, so a block reads its operand locally.
pub(crate) fn face_circulation(torus: &CubicalTorus, face: usize, velocity: &[Rat]) -> Rat {
    let edges = torus.face_edges(face);
    let values: Vec<Rat> = edges.iter().map(|e| velocity[*e].clone()).collect();
    dot(&values, &FACE_BOUNDARY.map(|s| Rat::from_integer(s.into())))
}

fn check(expected: usize, found: usize) -> Result<(), FluidError> {
    if expected == found {
        Ok(())
    } else {
        Err(FluidError::Shape {
            what: "cochain extent",
            expected,
            found,
        })
    }
}
