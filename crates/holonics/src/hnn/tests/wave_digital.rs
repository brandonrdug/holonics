//! The tick as a wave digital filter (L5b, October 11; Refs #73 #63 #62): what the classical
//! theorem gives it and what it does not.
//!
//! [definition] The claim under test (the endgame record §3b): "the HNN tick is the midpoint advance
//! of the field's Holarchy in which each contact's one-tick delay is a unit element". The tests state
//! the theorem's two halves and the refutation of the claim as written:
//!
//! - **the junction is the scattering chart of the Kirchhoff node** ([`JunctionLaw`],
//!   [`kirchhoff_node`], [`node_bond`]): the parallel adaptor's involution is the Dirac structure of
//!   one node with a common effort and no net flow, read in the waves of its ports;
//! - **the trapezoidal half** (Fettweis): the tick's anchors are the midpoint words of the ring's
//!   node Holon at the average of the arrivals over the step, and the tick is the ordered
//!   composition of the Holons' own midpoint words (contacts on the held outgoing waves of the tick,
//!   then the nodes), every state exact over several ticks, in the waves and in the wave power;
//! - **the unit-element half**: a bare contact is a swap of the two outgoing waves into the next
//!   tick's arrivals, a delay of one tick at the contact's conductance, and the common waves of a
//!   channel (equal arrivals, a vanishing node potential) alternate in sign;
//! - **the refutation**: the tick is not the midpoint advance of [`Field::holarchy`] for any
//!   admittances and in no chart. Its causal cone is one hop per tick and the midpoint's is global;
//!   the tick has the eigenvalue `−1`, which no Cayley transform has; its oscillation is strictly
//!   slower than the midpoint's by an exact positive amount; the two agree only on the
//!   equilibria and the sign-alternating common waves.

use num_traits::{One, Signed, Zero};

use super::support::{Draw, Medium, Parts, contact, small_field};
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::propagation::{
    ContactTransitLaw, JunctionLaw, Operands, TickBalance, kirchhoff_node, node_bond,
    participation,
};
use crate::hnn::word::{EndChange, Word};
use crate::holon::HolonState;
use crate::holon::conformance::check_declared_advance;
use crate::holon::law::{HolonLaw, ReferenceHolon, Scheme};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::{scale, sub, vstack};
use crate::ratio::polynomial::RationalPolynomial;
use crate::ratio::{Rat, integer, rat};

fn unit(n: usize, i: usize) -> Vec<Rat> {
    (0..n)
        .map(|j| if i == j { Rat::one() } else { Rat::zero() })
        .collect()
}

fn diag(values: &[i64]) -> ExactRatMatrix {
    ExactRatMatrix::from_diagonal(values.iter().map(|v| integer(*v)).collect()).unwrap()
}

/// A medium whose rings are plain storage (no passive part, no contrast port, skew slices zero):
/// each ring is a capacitor `C_r = hY_r/2`, the node of [`JunctionLaw`].
fn plain(field: &Field, seed: u64, parts: Parts) -> Medium {
    let mut medium = Medium::generic(field, seed, parts);
    for ring in 0..field.rings().len() {
        let n = field.ring(ring).width();
        medium.passive[ring] = ExactRatMatrix::zero(n, n).unwrap();
        medium.contrast[ring] = ExactRatMatrix::zero(n, n).unwrap();
        medium.slices[ring] = (0..n).map(|rho| (unit(n, rho), unit(n, rho))).collect();
        medium.standing[ring] = vec![Rat::zero(); n];
    }
    medium
}

/// The lossless contact forms of the refutation: on its two channel coordinates the storage factor
/// `diag(c₁, c₂)` (`C = diag(c₁², c₂²)`), the stiffness factor `diag(b₁, b₂)` (`K = diag(b₁², b₂²)`)
/// and `D = 0`.
fn lossless_with(medium: &mut Medium, storage: [i64; 2], stiffness: [i64; 2]) {
    for a in 0..medium.storage.len() {
        medium.storage[a] = diag(&storage);
        medium.stiffness[a] = diag(&stiffness);
        medium.dissipation[a] = diag(&[0, 0]);
    }
}

/// The base medium: `C = diag(1, 4)`, `K = 1`, `D = 0`.
fn lossless(medium: &mut Medium) {
    lossless_with(medium, [1, 2], [1, 1]);
}

/// A field, its medium and its operands at the cut under the exact law.
struct Net {
    field: Field,
    medium: Medium,
    operands: Operands,
}

fn take(x: &[Rat], at: &mut usize, n: usize) -> Vec<Rat> {
    let part = x[*at..*at + n].to_vec();
    *at += n;
    part
}

impl Net {
    fn new(field: Field, medium: Medium) -> Self {
        let operands =
            Operands::exact_at_cut(&field, &medium, &Current::at_rest(&field)).unwrap();
        Self {
            field,
            medium,
            operands,
        }
    }

    /// The wave state's length: the rings' storage, then each contact's arrivals and `(u, w)`.
    fn dimension(&self) -> usize {
        let rings: usize = self.field.rings().iter().map(|r| r.width()).sum();
        let contacts: usize = self
            .field
            .contacts()
            .iter()
            .map(|c| {
                let (g, h) = c.ends();
                self.field.ring(g).width() + self.field.ring(h).width() + 2 * c.width()
            })
            .sum();
        rings + contacts
    }

    fn pack(&self, change: &EndChange) -> Vec<Rat> {
        let mut x: Vec<Rat> = change.storage.concat();
        for (pair, state) in change.arrivals.iter().zip(&change.states) {
            x.extend(pair[0].iter().chain(&pair[1]).chain(&state[0]).chain(&state[1]).cloned());
        }
        x
    }

    fn unpack(&self, x: &[Rat]) -> EndChange {
        let mut at = 0;
        let storage = self
            .field
            .rings()
            .iter()
            .map(|r| take(x, &mut at, r.width()))
            .collect();
        let mut arrivals = Vec::new();
        let mut states = Vec::new();
        for c in self.field.contacts() {
            let (g, h) = c.ends();
            let from = take(x, &mut at, self.field.ring(g).width());
            let to = take(x, &mut at, self.field.ring(h).width());
            let u = take(x, &mut at, c.width());
            let w = take(x, &mut at, c.width());
            arrivals.push([from, to]);
            states.push([u, w]);
        }
        assert_eq!(at, x.len());
        let rings = self.field.rings().len();
        EndChange {
            storage,
            arrivals,
            states,
            resonators: vec![None; rings],
            resonator_phases: vec![None; rings],
        }
    }

    /// One full tick of the word (junction, element, contact transit) from `change`.
    fn tick(&self, change: &EndChange) -> (EndChange, TickBalance) {
        let zero: Vec<Vec<Rat>> = self
            .field
            .rings()
            .iter()
            .map(|r| vec![Rat::zero(); r.width()])
            .collect();
        let mut word =
            Word::continuing(&self.field, self.operands.clone(), change, &zero, 0).unwrap();
        let balance = word.tick().unwrap();
        (word.change().unwrap(), balance)
    }

    /// The arrivals ring `ring` reads, in its incident contacts' order.
    fn incoming<'a>(&self, change: &'a EndChange, ring: usize) -> Vec<&'a [Rat]> {
        self.operands
            .incident(ring)
            .iter()
            .map(|&a| change.arrivals[a][self.operands.end_slot(a, ring)].as_slice())
            .collect()
    }

    /// Every ring's anchor `v_r` (the participation of its storage wave and its arrivals).
    fn anchors(&self, change: &EndChange) -> Vec<Vec<Rat>> {
        (0..self.field.rings().len())
            .map(|r| {
                participation(
                    self.operands.exact_weights(r),
                    &change.storage[r],
                    &self.incoming(change, r),
                )
                .unwrap()
            })
            .collect()
    }

    /// The Holarchy's coordinates of a wave state: every ring's anchor (the node potential), then
    /// each contact's `(u, z = c_aᵀ w)`, the layout of `Field::holarchy`'s whole.
    fn chart(&self, change: &EndChange) -> Vec<Rat> {
        let mut x: Vec<Rat> = self.anchors(change).concat();
        for (a, state) in change.states.iter().enumerate() {
            x.extend(state[0].iter().cloned());
            x.extend(
                self.medium
                    .contact_storage(a)
                    .transpose()
                    .unwrap()
                    .apply(&state[1])
                    .unwrap(),
            );
        }
        x
    }

    /// The reference law of the field's Holarchy: its midpoint advance at the field's hop.
    fn midpoint(&self) -> ReferenceHolon {
        let holarchy = self.field.holarchy(&self.medium).unwrap();
        ReferenceHolon::new(
            holarchy.whole().clone(),
            self.field.step().clone(),
            Scheme::Midpoint,
        )
        .unwrap()
    }

    fn rest(&self) -> EndChange {
        self.unpack(&vec![Rat::zero(); self.dimension()])
    }
}

fn midpoint_step(law: &ReferenceHolon, x: &[Rat]) -> Vec<Rat> {
    law.advance(&HolonState::new(x.to_vec()), &[])
        .unwrap()
        .state
        .configuration
}

fn columns_matrix(columns: &[Vec<Rat>]) -> ExactRatMatrix {
    let rows = columns[0].len();
    ExactRatMatrix::shaped(
        rows,
        columns.len(),
        (0..rows)
            .map(|i| columns.iter().map(|c| c[i].clone()).collect())
            .collect(),
    )
    .unwrap()
}

/// `n` unit changes of the wave state, and their images as the columns of a matrix.
fn matrix_of(n: usize, image: impl Fn(&[Rat]) -> Vec<Rat>) -> ExactRatMatrix {
    columns_matrix(&(0..n).map(|j| image(&unit(n, j))).collect::<Vec<_>>())
}

fn identity_plus(m: &ExactRatMatrix, sign: i64) -> ExactRatMatrix {
    let identity = ExactRatMatrix::identity(m.rows()).unwrap();
    if sign > 0 {
        m.add(&identity).unwrap()
    } else {
        m.subtract(&identity).unwrap()
    }
}

// -------------------------------------------------------------------------------------------
// the junction is the scattering chart of the Kirchhoff node

/// Lean `HNN/Propagation.{junctionScattering_involutive, junctionScattering_isometry}` as the Potter
/// correspondence of a Dirac structure: the ring's junction `o = 2v − a`, `v = Σ G_p a_p/Σ G_p`
/// (the storage port first), read in the bonds `e_p = (a_p + o_p)/2`, `f_p = G_p(a_p − o_p)/2`,
/// sends every wave configuration into the Kirchhoff node (one common effort, no net flow), the
/// `ports` unit waves are independent, so the image is the whole node, and a wave that leaves the
/// scattering leaves the node. The bond's power vanishes: the junction contributes zero power.
#[test]
fn the_junction_is_the_scattering_chart_of_the_kirchhoff_node() {
    let field = small_field(&[2, 2, 2], vec![contact(0, 1, 1, 0), contact(1, 2, 1, 0)], 2);
    let net = Net::new(field.clone(), plain(&field, 3, Parts::default()));
    // Ring 1 meets both contacts: the storage port and two contact ends, conductances (2, 2, 2).
    let law = JunctionLaw::of(&net.operands, 1).unwrap();
    let width = law.width();
    let conductances: Vec<Rat> = std::iter::once(law.admittance().clone())
        .chain(law.conductances().iter().cloned())
        .collect();
    assert_eq!(conductances, vec![integer(2); 3]);
    let ports = conductances.len();
    let node = kirchhoff_node(ports).unwrap();
    assert_eq!(node.ports(), ports);
    let mut draw = Draw::new(9);
    let read = |storage: &[Rat], arrivals: &[Vec<Rat>], coordinate: usize| {
        let refs: Vec<&[Rat]> = arrivals.iter().map(Vec::as_slice).collect();
        let junction = law.scatter(storage, &refs).unwrap();
        let incident: Vec<Rat> = std::iter::once(storage[coordinate].clone())
            .chain(arrivals.iter().map(|a| a[coordinate].clone()))
            .collect();
        let outgoing: Vec<Rat> = std::iter::once(junction.storage_wave[coordinate].clone())
            .chain(junction.outgoing.iter().map(|o| o[coordinate].clone()))
            .collect();
        (incident, outgoing, junction)
    };
    // Every configuration of random waves scatters into the node, at every coordinate.
    let storage = draw.vector(width);
    let arrivals: Vec<Vec<Rat>> = (0..2).map(|_| draw.vector(width)).collect();
    for coordinate in 0..width {
        let (incident, outgoing, _) = read(&storage, &arrivals, coordinate);
        let bond = node_bond(&conductances, &incident, &outgoing).unwrap();
        assert!(node.contains(&bond).unwrap(), "coordinate {coordinate}");
        assert!(bond.power().is_zero(), "a junction contributes zero power");
    }
    // The unit waves give `ports` independent bonds of the node: the scattering's image is all of it.
    let mut rows = Vec::new();
    for p in 0..ports {
        let mut waves = vec![vec![Rat::zero(); width]; ports];
        waves[p][0] = Rat::one();
        let (incident, outgoing, _) = read(&waves[0], &waves[1..], 0);
        let bond = node_bond(&conductances, &incident, &outgoing).unwrap();
        assert!(node.contains(&bond).unwrap());
        rows.push(bond.flow().iter().chain(bond.effort()).cloned().collect::<Vec<_>>());
    }
    assert_eq!(ExactRatMatrix::new(rows).unwrap().rank().unwrap(), ports);
    // A wave that is not the scattering leaves the node (one outgoing wave moved).
    let (incident, mut outgoing, _) = read(&storage, &arrivals, 0);
    outgoing[1] = &outgoing[1] + Rat::one();
    let bond = node_bond(&conductances, &incident, &outgoing).unwrap();
    assert!(!node.contains(&bond).unwrap());
    // The junction law conforms to its declared midpoint scheme.
    let anchor = vec![Rat::zero(); width];
    let state = HolonState::new(anchor);
    let input = draw.vector(width * 2);
    let declared = check_declared_advance(&law, &state, &input).unwrap();
    assert!(declared.advance.balance.is_exact());
}

/// The junction law is the plain ring's node: a ring whose element rotates or dissipates (the generic
/// medium's skew slices and passive part) is refused, with its reason, not given a stub it does not have.
#[test]
fn a_rotating_ring_has_no_junction_law() {
    let field = small_field(&[2, 2], vec![contact(0, 1, 1, 0)], 1);
    let medium = Medium::generic(&field, 3, Parts::default());
    let operands =
        Operands::exact_at_cut(&field, &medium, &Current::at_rest(&field)).unwrap();
    assert!(matches!(
        JunctionLaw::of(&operands, 0),
        Err(crate::hnn::HnnError::Unadmitted { .. })
    ));
    assert!(JunctionLaw::new(integer(2), vec![integer(2)], Rat::one(), 4).is_ok());
    assert!(JunctionLaw::new(integer(2), Vec::new(), Rat::one(), 4).is_err());
    assert!(JunctionLaw::new(integer(0), vec![integer(2)], Rat::one(), 4).is_err());
}

// -------------------------------------------------------------------------------------------
// the trapezoidal half: the node's midpoint word and the ordered composition

/// The channel waves `ι_gᵀ o_(g→a)`, `ι_hᵀ o_(h→a)` of contact `a` from the rings' outgoing waves.
fn channel(
    net: &Net,
    a: usize,
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
) -> (Vec<Rat>, Vec<Rat>) {
    let (select_from, select_to) = net.operands.contacts()[a].selection();
    (
        select_from.iter().map(|&i| outgoing_from[i].clone()).collect(),
        select_to.iter().map(|&i| outgoing_to[i].clone()).collect(),
    )
}

/// The tick as the ordered composition of the Holons' own midpoint words. From `change`:
/// 1. each ring's junction scatters its storage and arrivals ([`JunctionLaw::scatter`]);
/// 2. each contact advances by its transit Holon [`ContactTransitLaw`] on the **held** outgoing waves
///    of this tick, reflecting `α − (2/G)ω` and `α + (2/G)ω` into the next arrivals;
/// 3. each stub reflects the node's wave, `s⁺ = 2v − s`;
/// 4. then the nodes' anchors are the node Holons' midpoint words at the **average of the arrivals**
///    before and after.
///
/// Returns the composed change and one node's advance per ring.
fn composed(
    net: &Net,
    laws: &[JunctionLaw],
    change: &EndChange,
) -> (EndChange, Vec<crate::holon::law::Advance>) {
    let h = net.field.step().clone();
    let rings = net.field.rings().len();
    let junctions: Vec<_> = (0..rings)
        .map(|r| laws[r].scatter(&change.storage[r], &net.incoming(change, r)).unwrap())
        .collect();
    let outgoing = |ring: usize, a: usize| {
        let position = net
            .operands
            .incident(ring)
            .iter()
            .position(|&b| b == a)
            .unwrap();
        junctions[ring].outgoing[position].clone()
    };
    let mut next = net.rest();
    for (r, junction) in junctions.iter().enumerate() {
        next.storage[r] = junction.storage_wave.clone();
    }
    for a in 0..net.field.contacts().len() {
        let contact = &net.operands.contacts()[a];
        let (g, hh) = contact.ends();
        let (o_from, o_to) = (outgoing(g, a), outgoing(hh, a));
        let (alpha_from, alpha_to) = channel(net, a, &o_from, &o_to);
        let transit = ContactTransitLaw::new(contact.clone(), h.clone()).unwrap();
        let state = HolonState::new(
            change.states[a][0]
                .iter()
                .chain(&change.states[a][1])
                .cloned()
                .collect(),
        );
        let input: Vec<Rat> = alpha_from.iter().chain(&alpha_to).cloned().collect();
        let advance = transit.advance(&state, &input).unwrap();
        let k = contact.width();
        let rate = transit
            .holon()
            .port_holon()
            .split(&advance.bond)
            .unwrap()
            .external
            .flow()[..k]
            .to_vec();
        let exchange = scale(&(integer(2) / contact.conductance()), &rate);
        let (select_from, select_to) = contact.selection();
        let mut arrive_from = o_from.clone();
        let mut arrive_to = o_to.clone();
        for (i, (&sf, &st)) in select_from.iter().zip(select_to).enumerate() {
            arrive_from[sf] = &alpha_from[i] - &exchange[i];
            arrive_to[st] = &alpha_to[i] + &exchange[i];
        }
        next.arrivals[a] = [arrive_from, arrive_to];
        let (u, w) = advance.state.configuration.split_at(k);
        next.states[a] = [u.to_vec(), w.to_vec()];
    }
    let before = net.anchors(change);
    let advances = (0..rings)
        .map(|r| {
            laws[r]
                .next_anchor(
                    &before[r],
                    &net.incoming(change, r),
                    &net.incoming(&next, r),
                )
                .unwrap()
        })
        .collect();
    (next, advances)
}

/// The trapezoidal half of Fettweis's theorem and the tick's schedule, at their consumers. On a
/// three-ring chain of plain rings (ring 1 meets two contacts) with contacts that store, stiffen and
/// dissipate, from a nonzero storage, nonzero arrivals and nonzero contact states, over four ticks:
/// - the word's tick equals the composition [`composed`] exactly, in every storage wave, arrival and
///   contact state;
/// - every ring's next anchor is its junction Holon's midpoint word from the anchor, at the average
///   of the arrivals at the two ends of the step, and that word's balance has residual zero:
///   `participation(s⁺, a⁺) = advance(participation(s, a), ½(a + a⁺))`;
/// - the word's wave power closes as `P⁺ = P − dissipation` at every tick (`TickBalance::closes`).
#[test]
fn the_tick_is_the_ordered_composition_of_the_holons_midpoint_words() {
    let field = small_field(&[2, 2, 2], vec![contact(0, 1, 1, 0), contact(1, 2, 1, 0)], 2);
    let parts = Parts {
        dissipative: true,
        stiff: true,
        store: true,
        ..Parts::default()
    };
    let net = Net::new(field.clone(), plain(&field, 21, parts));
    let laws: Vec<JunctionLaw> = (0..3)
        .map(|r| JunctionLaw::of(&net.operands, r).unwrap())
        .collect();
    let mut draw = Draw::new(5);
    let mut change = net.unpack(&draw.vector(net.dimension()));
    assert!(net.pack(&change).iter().any(|x| !x.is_zero()));
    for tick in 0..4 {
        let (executed, balance) = net.tick(&change);
        let (next, advances) = composed(&net, &laws, &change);
        assert_eq!(executed, next, "tick {tick}: the word is the composition");
        let after = net.anchors(&executed);
        for (r, advance) in advances.iter().enumerate() {
            assert_eq!(advance.state.configuration, after[r], "tick {tick} ring {r}");
            assert!(advance.balance.is_exact(), "tick {tick} ring {r}");
        }
        assert!(balance.closes());
        assert!(balance.dissipation >= Rat::zero());
        assert_eq!(balance.after, &balance.before - &balance.dissipation);
        if tick == 0 {
            // P = 34 rem 35/96, then 26 rem 1886548308087433/3284251047659808 (= 2⁵·3⁴·23²·109²·449²),
            // the first tick's dissipation 7 rem 81096435438490/102632845239369 (= 3⁴·23²·109²·449²).
            assert_eq!(balance.before, rat(3299, 96));
            assert_eq!(
                balance.dissipation,
                rat(799526352114073, 102632845239369)
            );
            assert_eq!(balance.after, rat(87277075547242441, 3284251047659808));
        }
        change = executed;
    }
}

// -------------------------------------------------------------------------------------------
// the unit-element half

/// A contact with no storage, stiffness or dissipation is a unit element: the two outgoing waves of
/// a tick are the next tick's arrivals, crossed (`a_(g←a)⁺ = o_(h→a)`, `a_(h←a)⁺ = o_(g→a)` on the
/// channel; off it each wave reflects back to its own ring), a delay of one tick whose characteristic
/// admittance is the contact's conductance `G_a`. With the rings' admittance equal to it
/// (`Y_r = G_a = 2`), the whole map is of order **four**, `T⁴ = I`: the front crosses the contact,
/// reflects at the far ring's stub, and comes home, and the unread contact states `(u, w)` return with
/// it.
#[test]
fn a_bare_contact_is_a_unit_element_and_the_tick_is_of_order_four() {
    let field = small_field(&[2, 2], vec![contact(0, 1, 1, 0)], 1);
    let net = Net::new(field.clone(), plain(&field, 4, Parts::default()));
    let law: Vec<JunctionLaw> = (0..2)
        .map(|r| JunctionLaw::of(&net.operands, r).unwrap())
        .collect();
    let mut draw = Draw::new(8);
    let start = net.unpack(&draw.vector(net.dimension()));
    let (after, _) = net.tick(&start);
    let o: Vec<Vec<Rat>> = (0..2)
        .map(|r| {
            law[r]
                .scatter(&start.storage[r], &net.incoming(&start, r))
                .unwrap()
                .outgoing[0]
                .clone()
        })
        .collect();
    let (select_from, select_to) = net.operands.contacts()[0].selection();
    for (&sf, &st) in select_from.iter().zip(select_to) {
        assert_eq!(after.arrivals[0][0][sf], o[1][st], "the far wave arrives");
        assert_eq!(after.arrivals[0][1][st], o[0][sf], "the near wave arrives");
    }
    // Off the channel each wave reflects to its own ring.
    for i in (0..4).filter(|i| !select_from.contains(i)) {
        assert_eq!(after.arrivals[0][0][i], o[0][i]);
        assert_eq!(after.arrivals[0][1][i], o[1][i]);
    }
    // The conductance equals the rings' admittance, so four ticks return the waves.
    assert_eq!(net.operands.contacts()[0].conductance(), net.operands.rings()[0].admittance());
    let mut change = start.clone();
    for _ in 0..4 {
        change = net.tick(&change).0;
    }
    assert_eq!(change, start);
    // The whole map is of order four: `T⁴ = I` on the 20 coordinates.
    let tick = matrix_of(net.dimension(), |e| net.pack(&net.tick(&net.unpack(e)).0));
    let square = tick.multiply(&tick).unwrap();
    let fourth = square.multiply(&square).unwrap();
    assert_eq!(fourth, ExactRatMatrix::identity(net.dimension()).unwrap());
}

/// The common waves of a channel alternate in sign. With equal arrivals `α` at the two ends of a
/// contact's channel and each stub at `s = −(G/Y)α` (so every node potential vanishes), the contact
/// exchanges nothing (`o_g = o_h = −α`, `ζ = 0`) and the tick returns `−x` exactly, for any contact:
/// the eigenvalue `−1`. These modes read zero in every node potential and every contact state.
#[test]
fn the_common_waves_of_a_channel_are_the_eigenvalue_minus_one() {
    let field = small_field(&[2, 2], vec![contact(0, 1, 1, 0)], 1);
    let mut medium = plain(&field, 4, Parts::default());
    lossless(&mut medium);
    let net = Net::new(field, medium);
    let contact = &net.operands.contacts()[0];
    let (select_from, select_to) = contact.selection();
    let ratio = contact.conductance() / net.operands.rings()[0].admittance();
    let alpha = [rat(3, 2), rat(-5, 3)];
    let mut x = net.rest();
    for (i, (&sf, &st)) in select_from.iter().zip(select_to).enumerate() {
        x.arrivals[0][0][sf] = alpha[i].clone();
        x.arrivals[0][1][st] = alpha[i].clone();
        x.storage[0][sf] = -&ratio * &alpha[i];
        x.storage[1][st] = -&ratio * &alpha[i];
    }
    assert!(net.chart(&x).iter().all(Zero::is_zero));
    let (y, _) = net.tick(&x);
    let negated: Vec<Rat> = net.pack(&x).iter().map(|v| -v).collect();
    assert_eq!(net.pack(&y), negated);
}

// -------------------------------------------------------------------------------------------
// the refutation

/// The tick is not the midpoint advance of the field's Holarchy: the smallest field. Two plain rings
/// of period 2 (`Y_r = 2`, `h = 1`, so `C_r = hY_r/2 = 1`, the Holarchy's own unit capacitance), one
/// contact on one node (`G_a = 2`) with `C = diag(1, 4)`, `K = 1`, `D = 0`. From an impulse in the
/// first ring's stub (`s = e_0`), the chart `ψ` reads (node potentials, `u`, `z = cᵀw`):
///
/// ```text
///             ψ(x⁰)             tick ψ(x¹)        midpoint M ψ(x⁰)
/// x₀,₀        1/2               5/14              5/14
/// x₁,₀        0                 1/7               1/7
/// u₀          0                 2/7               1/7
/// z₀          0                 4/7               2/7
/// ```
///
/// The contact's state is moved twice as far by the tick (its drive is the full outgoing wave
/// `o = 2v − a`, behind the port resistances); two ticks later the node potentials differ too
/// (`23/98` against `17/98` at the first ring). The tick conserves the wave power
/// `P = 1/2` and changes the Holarchy's energy `E(ψx)` from `1/8` to `109/392`; the midpoint keeps
/// `E = 1/8`, so the tick is a different scheme with a different conserved form.
#[test]
fn the_tick_is_not_the_midpoint_advance_of_the_fields_holarchy() {
    let field = small_field(&[2, 2], vec![contact(0, 1, 1, 0)], 1);
    let mut medium = plain(&field, 4, Parts::default());
    lossless(&mut medium);
    let net = Net::new(field, medium);
    assert_eq!(net.operands.step(), &integer(1));
    assert_eq!(net.operands.rings()[0].admittance(), &integer(2));
    assert_eq!(net.operands.contacts()[0].conductance(), &integer(2));
    let reference = net.midpoint();
    let holon = reference.holon();
    let energy = |x: &[Rat]| holon.energy_at(0, x).unwrap();
    let mut impulse = net.rest();
    impulse.storage[0][0] = Rat::one();
    let mut tick_chart = net.chart(&impulse);
    let mut mid_chart = tick_chart.clone();
    assert_eq!(energy(&tick_chart), rat(1, 8));
    // Coordinates: ring 0 at 0..4, ring 1 at 4..8, u at 8..10, z at 10..12.
    let at = |x: &[Rat]| (x[0].clone(), x[4].clone(), x[8].clone(), x[10].clone());
    assert_eq!(
        at(&tick_chart),
        (rat(1, 2), Rat::zero(), Rat::zero(), Rat::zero())
    );
    let mut state = impulse.clone();
    let power = {
        let (_, balance) = net.tick(&impulse);
        assert_eq!(balance.before, rat(1, 2));
        assert_eq!(balance.after, rat(1, 2));
        balance.before
    };
    // The wave states `(s₀, s₁, a₀, a₁, u, w)` of the first channel coordinate, tick by tick.
    let waves = [
        [rat(0, 1), rat(0, 1), rat(5, 7), rat(2, 7), rat(2, 7), rat(4, 7)],
        [rat(5, 7), rat(2, 7), rat(-12, 49), rat(12, 49), rat(26, 49), rat(-4, 49)],
        [rat(-12, 49), rat(12, 49), rat(271, 343), rat(72, 343), rat(156, 343), rat(-24, 343)],
        [rat(271, 343), rat(72, 343), rat(156, 2401), rat(-156, 2401), rat(348, 2401), rat(-1320, 2401)],
    ];
    let expected = [
        (
            (rat(5, 14), rat(1, 7), rat(2, 7), rat(4, 7)),
            (rat(5, 14), rat(1, 7), rat(1, 7), rat(2, 7)),
        ),
        (
            (rat(23, 98), rat(13, 49), rat(26, 49), rat(-4, 49)),
            (rat(17, 98), rat(16, 49), rat(16, 49), rat(4, 49)),
        ),
        (
            (rat(187, 686), rat(78, 343), rat(156, 343), rat(-24, 343)),
            (rat(181, 686), rat(81, 343), rat(81, 343), rat(-90, 343)),
        ),
        (
            (rat(2053, 4802), rat(174, 2401), rat(348, 2401), rat(-1320, 2401)),
            (rat(2273, 4802), rat(64, 2401), rat(64, 2401), rat(-376, 2401)),
        ),
    ];
    for (tick, (tick_reading, mid_reading)) in expected.iter().enumerate() {
        let (next, balance) = net.tick(&state);
        assert_eq!(balance.after, power, "the tick conserves the wave power");
        state = next;
        assert_eq!(
            [
                state.storage[0][0].clone(),
                state.storage[1][0].clone(),
                state.arrivals[0][0][0].clone(),
                state.arrivals[0][1][0].clone(),
                state.states[0][0][0].clone(),
                state.states[0][1][0].clone(),
            ],
            waves[tick],
            "the wave state at tick {}",
            tick + 1
        );
        tick_chart = net.chart(&state);
        mid_chart = midpoint_step(&reference, &mid_chart);
        assert_eq!(&at(&tick_chart), tick_reading, "tick {}", tick + 1);
        assert_eq!(&at(&mid_chart), mid_reading, "midpoint {}", tick + 1);
        assert_ne!(tick_chart, mid_chart);
        assert_eq!(energy(&mid_chart), rat(1, 8), "the midpoint keeps E exactly");
    }
    let (first, _) = net.tick(&impulse);
    assert_eq!(energy(&net.chart(&first)), rat(109, 392));
    // The first tick already differs, in the contact's state.
    let one = net.chart(&first);
    let two = midpoint_step(&reference, &net.chart(&impulse));
    assert_eq!(one[0], two[0]);
    assert_eq!(sub(&one, &two)[8], rat(1, 7));
    assert_eq!(sub(&one, &two)[10], rat(2, 7));
}

/// The support: the tick's cone is one contact hop per tick and the midpoint's is global. On a chain
/// of three plain rings (a stub impulse at ring 0), the tick leaves ring 2 exactly at rest after one
/// tick (storage, arrivals and anchor zero) and moves it after two, while the midpoint advance reaches
/// ring 2's first coordinate at once (`1/48`). A midpoint solve would change the propagation's
/// support (`wave.staggered-not-midpoint`, `wave.lattice-cone`).
#[test]
fn the_midpoint_reaches_the_far_ring_where_the_tick_does_not() {
    let field = small_field(&[2, 2, 2], vec![contact(0, 1, 1, 0), contact(1, 2, 1, 0)], 2);
    let mut medium = plain(&field, 4, Parts::default());
    lossless(&mut medium);
    let net = Net::new(field, medium);
    let reference = net.midpoint();
    let mut impulse = net.rest();
    impulse.storage[0][0] = Rat::one();
    let (one, _) = net.tick(&impulse);
    assert!(one.storage[2].iter().all(Zero::is_zero));
    assert!(one.arrivals[1][1].iter().all(Zero::is_zero));
    assert!(net.anchors(&one)[2].iter().all(Zero::is_zero));
    let (two, _) = net.tick(&one);
    assert!(!two.arrivals[1][1].iter().all(Zero::is_zero), "the front reaches ring 2 at tick two");
    let mid = midpoint_step(&reference, &net.chart(&impulse));
    assert_eq!(mid[8], rat(1, 48), "the midpoint's global solve reaches ring 2 in one word");
    assert!(mid[9].is_zero(), "and only its first coordinate here");
}

/// The oscillating pairs `x² − c x + 1` of the antisymmetric sector, exactly: the tick's `c` is the
/// trace of its sector and the midpoint's the Cayley of `ω² = (2/C_r + K)/C` at `C_r = hY/2`
/// ([`the_tick_oscillates_slower_than_the_midpoint_by_an_exact_amount`]). Returns
/// `(c_tick, c_mid, c_tick − c_mid, the identity's right side)`.
fn oscillation(y: &Rat, g: &Rat, c: &Rat, k: &Rat, h: &Rat) -> (Rat, Rat, Rat, Rat) {
    let two = integer(2);
    let k_tilde = h * h * k;
    let (u, yy) = (h / g, h / y);
    let numerator_tick = integer(4) * c - &k_tilde + integer(4) * &u - integer(8) * &u * &yy / (&u + &yy);
    let denominator_tick = &two * c + &two * &u + &k_tilde / &two;
    let numerator_mid = &two * c - &two * &yy - &k_tilde / &two;
    let denominator_mid = c + &yy + &k_tilde / integer(4);
    let (c_tick, c_mid) = (
        &numerator_tick / &denominator_tick,
        &numerator_mid / &denominator_mid,
    );
    let amount = (integer(8) * c * &yy * &yy + integer(8) * &u * &u * &yy + &two * &u * &u * &k_tilde)
        / (&u + &yy);
    let identity = &amount / (&denominator_tick * &denominator_mid);
    let difference = &c_tick - &c_mid;
    (c_tick, c_mid, difference, identity)
}

fn quadratic(c: &Rat) -> RationalPolynomial {
    RationalPolynomial::new(vec![Rat::one(), -c.clone(), Rat::one()])
}

fn power(p: &RationalPolynomial, k: usize) -> RationalPolynomial {
    (0..k).fold(RationalPolynomial::one(), |a, _| a.times(p))
}

/// The tick's and the midpoint's maps on the two-ring field of the refutation at the lossless medium
/// `(storage, stiffness)` factors: `T` the tick's 20 × 20 map on the waves, `M` the midpoint's 12 × 12 map
/// on the Holarchy's coordinates, `ψ` the 12 × 20 chart of node potentials, `u` and `z = cᵀw`.
fn two_ring_maps(
    storage: [i64; 2],
    stiffness: [i64; 2],
) -> (ExactRatMatrix, ExactRatMatrix, ExactRatMatrix) {
    let field = small_field(&[2, 2], vec![contact(0, 1, 1, 0)], 1);
    let mut medium = plain(&field, 4, Parts::default());
    lossless_with(&mut medium, storage, stiffness);
    let net = Net::new(field, medium);
    let reference = net.midpoint();
    let (n, m) = (net.dimension(), reference.holon().counts().storage);
    assert_eq!((n, m), (20, 12));
    (
        matrix_of(n, |e| net.pack(&net.tick(&net.unpack(e)).0)),
        matrix_of(m, |e| midpoint_step(&reference, e)),
        matrix_of(n, |e| net.chart(&net.unpack(e))),
    )
}

/// The spectra are the exact formulas, on three media. With `Y = G = 2`, `h = 1` and the channel
/// coordinates' `(C, K)` the squares of the factors,
/// `charpoly T = (x − 1)⁸(x + 1)⁸ q(c_tick₁) q(c_tick₂)` and `charpoly M = (x − 1)⁸ q(c_mid₁) q(c_mid₂)`,
/// `q(c) = x² − c x + 1`: the base medium reads `6/7`, `30/19` against `2/7`, `26/19`. The
/// eigenvalue `−1` (eight times, the rings' alternating pairs and the channel's common waves) is the
/// tick's alone: `M + I` is invertible, as every Cayley transform's is.
#[test]
fn the_spectra_are_the_exact_oscillation_formulas() {
    let (y, g, h) = (integer(2), integer(2), Rat::one());
    let minus = RationalPolynomial::new(vec![-Rat::one(), Rat::one()]);
    let plus = RationalPolynomial::new(vec![Rat::one(), Rat::one()]);
    for (storage, stiffness) in [([1, 2], [1, 1]), ([2, 3], [1, 2]), ([1, 1], [3, 1])] {
        let (tick, midpoint, _) = two_ring_maps(storage, stiffness);
        let mut expected_tick = power(&minus, 8).times(&power(&plus, 8));
        let mut expected_midpoint = power(&minus, 8);
        for coordinate in 0..2 {
            let c = integer(storage[coordinate] * storage[coordinate]);
            let k = integer(stiffness[coordinate] * stiffness[coordinate]);
            let (c_tick, c_mid, difference, identity) = oscillation(&y, &g, &c, &k, &h);
            assert_eq!(difference, identity);
            assert!(c_tick > c_mid);
            expected_tick = expected_tick.times(&quadratic(&c_tick));
            expected_midpoint = expected_midpoint.times(&quadratic(&c_mid));
        }
        assert_eq!(tick.characteristic_polynomial().unwrap(), expected_tick);
        assert_eq!(midpoint.characteristic_polynomial().unwrap(), expected_midpoint);
        assert_eq!(identity_plus(&tick, 1).kernel_basis().unwrap().len(), 8);
        assert!(identity_plus(&midpoint, 1).kernel_basis().unwrap().is_empty());
    }
    // The base medium's readings, as recorded.
    let (c_tick, c_mid, difference, _) = oscillation(&y, &g, &integer(1), &integer(1), &h);
    assert_eq!((c_tick, c_mid, difference), (rat(6, 7), rat(2, 7), rat(4, 7)));
    let (c_tick, c_mid, difference, _) = oscillation(&y, &g, &integer(4), &integer(1), &h);
    assert_eq!((c_tick, c_mid, difference), (rat(30, 19), rat(26, 19), rat(4, 19)));
}

/// No linear chart makes the tick the midpoint of the Holarchy, in three exact readings on the
/// two-ring field of the refutation (the spectrum is
/// [`the_spectra_are_the_exact_oscillation_formulas`]):
/// 1. **no onto chart intertwines** `T` and `M`: the spectrum of `M` is not contained in that of `T`
///    (the oscillating pairs differ), so no onto linear `Φ` has `ΦT = MΦ`;
/// 2. **the defect `ψT − Mψ`** is nonzero, and the largest `T`-invariant subspace on which it
///    vanishes has dimension 14 of 20: the fixed points (8) and the sign-alternating common waves that
///    read zero potential (6); the oscillating sector and its alternating partner (6) disagree;
/// 3. **the equilibria agree**: `ψ` maps the fixed points of the tick onto the equilibria of the
///    Holarchy (`ker(T − I)` onto `ker(M − I)`, both of dimension 8): Fettweis's `s = 0 ↔ z = 1`.
#[test]
fn no_chart_makes_the_tick_the_midpoint_of_the_fields_holarchy() {
    let (tick, midpoint, psi) = two_ring_maps([1, 2], [1, 1]);
    let n = tick.rows();
    // 1. The spectrum of M is not contained in the tick's: its oscillating factors do not divide.
    let (tick_polynomial, midpoint_polynomial) = (
        tick.characteristic_polynomial().unwrap(),
        midpoint.characteristic_polynomial().unwrap(),
    );
    let (_, remainder) = tick_polynomial.divided_by(&midpoint_polynomial).unwrap();
    assert!(!remainder.is_zero());
    let (_, remainder) = tick_polynomial.divided_by(&quadratic(&rat(2, 7))).unwrap();
    assert!(!remainder.is_zero());
    // 2. The defect and its largest invariant kernel.
    let defect = psi
        .multiply(&tick)
        .unwrap()
        .subtract(&midpoint.multiply(&psi).unwrap())
        .unwrap();
    assert!(defect.entries().iter().any(|x| !x.is_zero()));
    let mut stack = defect.clone();
    let mut power_of_tick = ExactRatMatrix::identity(n).unwrap();
    for _ in 0..n {
        power_of_tick = tick.multiply(&power_of_tick).unwrap();
        stack = vstack(&stack, &defect.multiply(&power_of_tick).unwrap()).unwrap();
    }
    assert_eq!(stack.kernel_basis().unwrap().len(), 14);
    // 3. The equilibria.
    let fixed = identity_plus(&tick, -1).kernel_basis().unwrap();
    assert_eq!(fixed.len(), 8);
    let equilibria = identity_plus(&midpoint, -1);
    assert_eq!(equilibria.kernel_basis().unwrap().len(), 8);
    let images: Vec<Vec<Rat>> = fixed.iter().map(|v| psi.apply(v).unwrap()).collect();
    for image in &images {
        assert!(equilibria.apply(image).unwrap().iter().all(Zero::is_zero));
    }
    assert_eq!(columns_matrix(&images).rank().unwrap(), 8);
}

/// The phase advance of the tick against the midpoint's, exactly. For two identical plain rings at
/// the matched capacitance `C_r = hY/2` joined by a lossless contact `(C, K)` of conductance `G`,
/// the oscillating pair of the antisymmetric sector is `x² − c x + 1` with
///
/// ```text
/// c_tick = [4C − h²K + 4h/G − 8h/(Y + G)] / [2C + 2h/G + h²K/2]      (the trace of the sector)
/// c_mid  = [2C − 2h/Y − h²K/2] / [C + h/Y + h²K/4]                    (the Cayley of ω² = (2/C_r + K)/C)
/// c_tick − c_mid = (8C y² + 8u²y + 2u²h²K) / ((u + y) D_T D_M),   u = h/G, y = h/Y,
/// ```
///
/// positive for every positive `C`, `Y`, `G`, `h` and `K ≥ 0` (`D_T`, `D_M` the denominators): the
/// tick's oscillation is strictly slower than the Holarchy's midpoint at every admittance. The test
/// reads the identity exactly on a grid of admittances, hops and media; the spectra of the real tick
/// and midpoint are the formulas' ([`the_spectra_are_the_exact_oscillation_formulas`]).
#[test]
fn the_tick_oscillates_slower_than_the_midpoint_by_an_exact_amount() {
    for (y, g, c, k, h) in [
        (2, 2, 1, 1, rat(1, 1)),
        (2, 2, 4, 1, rat(1, 1)),
        (1, 3, 2, 0, rat(1, 1)),
        (5, 1, 1, 7, rat(1, 2)),
        (3, 8, 5, 2, rat(3, 1)),
    ] {
        let (y, g, c, k) = (integer(y), integer(g), integer(c), integer(k));
        let (c_tick, c_mid, difference, identity) = oscillation(&y, &g, &c, &k, &h);
        assert_eq!(difference, identity);
        assert!(c_tick > c_mid);
        assert!(identity.is_positive());
    }
}
