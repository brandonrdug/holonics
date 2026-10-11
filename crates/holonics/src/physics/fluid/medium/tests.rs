//! The fluid medium's acceptance, each read exactly: (a) the balance closes per tick with the heat
//! at the thermal port; (b) ideal flow books its divergence and staggering work, and Kelvin's
//! circulation reads the Lamb flux; (c) the causal cone of one hop per tick, against the whole
//! midpoint's global reach; (d) the medium drives a ring through a vertex's pressure port; (e)
//! helicity is read in three dimensions; the complex fibre keeps its signed, indefinite exchange.
//! Readings print with `--nocapture`.

use num_traits::{One, Signed, Zero};

use super::*;
use crate::holon::parametron::{LoadedParametron, Parametron, SymmetricQuartic};
use crate::physics::fluid::control_volume::vorticity;
use crate::physics::thermal::{ThermalCell, ViscousWork};
use crate::ratio::rat;

fn medium(extents: &[usize], fibre: Fibre, viscosity: Rat) -> FluidMedium {
    FluidMedium::new(
        CubicalTorus::new(extents.to_vec()).unwrap(),
        FluidMaterial::new(Rat::one(), Rat::one(), viscosity).unwrap(),
        fibre,
        rat(1, 2),
    )
    .unwrap()
}

/// A deterministic exact field of small rationals.
fn field(extent: usize, seed: i64) -> Vec<Rat> {
    (0..extent as i64)
        .map(|i| rat((i * 7 + seed * 3 + i * i) % 11 - 5, 4))
        .collect()
}

fn generic(medium: &FluidMedium, seed: i64, clock: u64) -> FluidState {
    let w = medium.fibre().width();
    FluidState::at(
        field(w * medium.torus().vertices(), seed),
        field(w * medium.torus().edges(), seed + 1),
        clock,
    )
}

fn pulse(medium: &FluidMedium, vertex: usize) -> FluidState {
    let mut pressure = vec![Rat::zero(); medium.fibre().width() * medium.torus().vertices()];
    pressure[vertex] = Rat::one();
    FluidState::new(
        pressure,
        vec![Rat::zero(); medium.fibre().width() * medium.torus().edges()],
    )
}

/// The cycle `Σ_x (x, 0, …)·e₀`: a non-contractible line of the torus.
fn line(torus: &CubicalTorus) -> Vec<Rat> {
    let mut cycle = vec![Rat::zero(); torus.edges()];
    for x in 0..torus.extents()[0] {
        let mut point = vec![0; torus.dimension()];
        point[0] = x;
        cycle[torus.edge(torus.vertex(&point), 0)] = Rat::one();
    }
    cycle
}

/// The boundary chain of one face.
fn face_cycle(torus: &CubicalTorus, face: usize) -> Vec<Rat> {
    let mut cycle = vec![Rat::zero(); torus.edges()];
    for (edge, sign) in torus.face_edges(face).iter().zip(torus::FACE_BOUNDARY) {
        cycle[*edge] += Rat::from_integer(sign.into());
    }
    cycle
}

/// The decimal digits of the largest denominator a point carries: the carrier's size.
fn carrier(state: &FluidState) -> usize {
    state
        .pressure()
        .iter()
        .chain(state.velocity())
        .map(|x| x.denom().to_string().len())
        .max()
        .unwrap_or(0)
}

/// Every tick's receipt agrees with itself: the parts compose the change, the shears close, the
/// heat is the faces' series, and the balance's residual is zero.
fn check_receipt(medium: &FluidMedium, state: &FluidState, tick: &FluidTick) {
    assert!(
        tick.balance.is_exact(),
        "residual {}",
        tick.balance.residual
    );
    if let Some(wave) = &tick.acoustic.wave {
        assert!(wave.is_exact());
    }
    let parts = add(
        &add(&tick.velocity.lamb, &tick.velocity.viscous),
        &tick.velocity.pressure,
    );
    assert_eq!(sub(tick.next.velocity(), state.velocity()), parts);
    assert_eq!(
        sub(tick.next.pressure(), state.pressure()),
        add(&tick.pressure.transport, &tick.pressure.divergence)
    );
    let heat: Rat = tick.face_heat.iter().map(|(_, h)| h).sum();
    assert_eq!(heat, tick.balance.dissipated);
    assert_eq!(tick.next.clock(), state.clock() + 1);
    assert_eq!(tick.phase, medium.phase(state.clock()));
    assert_eq!(
        tick.balance.stored_change,
        -tick.balance.dissipated.clone()
            + &tick.balance.port
            + &tick.divergence_work
            + &tick.exchange
            + &tick.balance.discretization_defect
    );
}

#[test]
fn the_torus_closes_and_its_colours_partition_the_cells() {
    for extents in [vec![4, 4], vec![2, 4], vec![2, 2, 2], vec![4, 2, 2]] {
        let torus = CubicalTorus::new(extents.clone()).unwrap();
        let v: usize = extents.iter().product();
        let d = extents.len();
        assert_eq!(torus.complex().cells(0), v);
        assert_eq!(torus.complex().cells(1), d * v);
        assert_eq!(torus.complex().cells(2), d * (d - 1) / 2 * v);
        let mut seen = vec![0usize; torus.edges()];
        for colour in torus.edge_colours() {
            let mut ends = Vec::new();
            for edge in colour {
                seen[edge] += 1;
                let (a, b) = torus.edge_ends(edge);
                ends.extend([a, b]);
            }
            let count = ends.len();
            ends.sort_unstable();
            ends.dedup();
            assert_eq!(ends.len(), count);
        }
        assert!(seen.iter().all(|n| *n == 1));
        let mut seen = vec![0usize; torus.faces()];
        for colour in torus.face_colours() {
            let mut edges = Vec::new();
            for face in colour {
                seen[face] += 1;
                edges.extend(torus.face_edges(face));
            }
            let count = edges.len();
            edges.sort_unstable();
            edges.dedup();
            assert_eq!(edges.len(), count);
        }
        assert!(seen.iter().all(|n| *n == 1));
    }
    assert_eq!(
        CubicalTorus::new(vec![4, 3]),
        Err(FluidError::Extent {
            direction: 1,
            extent: 3
        })
    );
}

/// The strict Courant condition `h²β < 4`, `β = 4dK/ρ₀`, is the medium's admission; the clock's
/// turn on the plane is `S = 1 + 4 + 2`.
#[test]
fn a_tick_beyond_the_courant_bound_is_refused() {
    let refused = FluidMedium::new(
        CubicalTorus::new(vec![4, 4]).unwrap(),
        FluidMaterial::new(Rat::one(), Rat::one(), Rat::zero()).unwrap(),
        Fibre::Real,
        rat(3, 4),
    );
    // β = 8, h² β = 9/16 · 8 = 9/2.
    assert_eq!(refused, Err(FluidError::Courant { bound: rat(9, 2) }));
    let admitted = medium(&[4, 4], Fibre::Real, Rat::zero());
    assert_eq!(admitted.turn(), 7);
    assert_eq!(admitted.phase(7), Phase::Shears);
    assert_eq!(admitted.phase(4), Phase::Transport(3));
    assert_eq!(admitted.phase(13), Phase::Faces(1));
}

/// (a) **The balance closes every tick and the viscous heat reaches the thermal port.** One turn
/// of the 4×4 torus at `ν = 1/3` from a vortical, compressed start: every tick's residual is zero,
/// the stored change is `−heat + divergence work + staggering work`, the heat is the face blocks'
/// series, the thermal port's internal gain over the tick is exactly the heat, and the mass is
/// exact.
#[test]
fn the_balance_closes_every_tick_and_the_heat_reaches_the_thermal_port() {
    let medium = medium(&[4, 4], Fibre::Real, rat(1, 3));
    let mut state = generic(&medium, 1, 0);
    let mass = medium.mass(&state);
    let cell = ThermalCell::new(Rat::one(), Rat::one()).unwrap();
    let mut heated = 0;
    for _ in 0..medium.turn() {
        let tick = medium.tick(&state).unwrap();
        check_receipt(&medium, &state, &tick);
        let received = ViscousWork::received(&tick.heat)
            .unwrap()
            .receive(&cell, medium.tick_length())
            .unwrap();
        assert_eq!(received.internal_gain, tick.balance.dissipated);
        if tick.balance.dissipated.is_positive() {
            heated += 1;
        }
        assert_eq!(medium.mass(&tick.next), mass);
        println!(
            "(a) tick {} {:?}: stored {} = -heat {} + divergence work {} + staggering work {}; carrier {} digits",
            state.clock(),
            tick.phase,
            tick.balance.stored_change,
            tick.balance.dissipated,
            tick.divergence_work,
            tick.balance.discretization_defect,
            carrier(&tick.next)
        );
        state = tick.next;
    }
    assert_eq!(heated, 2);
}

/// (b) **Ideal flow books its divergence and staggering work, and Kelvin's circulation reads the
/// Lamb flux.** One turn at `ν = 0`: no heat; the shears change `E_s` by exactly zero; the transport
/// ticks by exactly the divergence work; the face ticks by exactly the staggering work. On a
/// non-contractible line and on one face's boundary, the circulation's change is exactly
/// `⟨Lamb, γ⟩ + ⟨viscous, γ⟩`, and the pressure shear's part is exactly zero on every cycle.
#[test]
fn ideal_flow_books_its_work_and_kelvin_reads_the_lamb_flux() {
    let medium = medium(&[4, 4], Fibre::Real, Rat::zero());
    let torus = medium.torus().clone();
    let cycles = [line(&torus), face_cycle(&torus, 5)];
    let mut state = generic(&medium, 2, 0);
    let start = medium.energy(&state).unwrap();
    let mut booked = Rat::zero();
    for _ in 0..medium.turn() {
        let tick = medium.tick(&state).unwrap();
        check_receipt(&medium, &state, &tick);
        assert!(tick.balance.dissipated.is_zero());
        match tick.phase {
            Phase::Shears => assert!(tick.balance.stored_change.is_zero()),
            Phase::Transport(_) => assert_eq!(tick.balance.stored_change, tick.divergence_work),
            Phase::Faces(_) => assert_eq!(
                tick.balance.stored_change,
                tick.balance.discretization_defect
            ),
        }
        booked += &tick.balance.stored_change;
        for (name, cycle) in ["line", "face"].iter().zip(&cycles) {
            let before = medium.circulation(state.velocity(), 0, cycle).unwrap();
            let after = medium.circulation(tick.next.velocity(), 0, cycle).unwrap();
            let lamb = dot(&tick.velocity.lamb, cycle);
            let viscous = dot(&tick.velocity.viscous, cycle);
            assert!(dot(&tick.velocity.pressure, cycle).is_zero());
            assert_eq!(&after - &before, &lamb + &viscous);
            println!(
                "(b) tick {} {:?} {name}: circulation {before} -> {after}; Lamb {lamb}, viscous {viscous}",
                state.clock(),
                tick.phase
            );
        }
        println!(
            "(b) tick {} {:?}: stored {} (divergence work {}, staggering work {})",
            state.clock(),
            tick.phase,
            tick.balance.stored_change,
            tick.divergence_work,
            tick.balance.discretization_defect
        );
        state = tick.next;
    }
    assert_eq!(medium.energy(&state).unwrap() - start, booked);
}

/// (b) **Irrotational flow keeps every circulation exactly zero.** A pressure pulse from rest at
/// `ν = 1/3`, over a turn and a shear: the shears add only exact gradients and the transport moves
/// only pressure, so every face's vorticity, the line's circulation, the Lamb turn and the viscous
/// heat stay exactly zero, and Kelvin's circulation is conserved on every cycle.
#[test]
fn a_pulse_from_rest_never_makes_vorticity() {
    let medium = medium(&[4, 4], Fibre::Real, rat(1, 3));
    let torus = medium.torus().clone();
    let mut state = pulse(&medium, 0);
    for _ in 0..=medium.turn() {
        let tick = medium.tick(&state).unwrap();
        check_receipt(&medium, &state, &tick);
        assert!(
            vorticity(torus.complex(), tick.next.velocity())
                .unwrap()
                .iter()
                .all(Zero::is_zero)
        );
        assert!(
            medium
                .circulation(tick.next.velocity(), 0, &line(&torus))
                .unwrap()
                .is_zero()
        );
        assert!(tick.velocity.lamb.iter().all(Zero::is_zero));
        assert!(tick.face_heat.is_empty());
        state = tick.next;
    }
}

/// The vertices whose pressure differs and the edges whose velocity differs between two points.
fn changed(a: &FluidState, b: &FluidState) -> (Vec<usize>, Vec<usize>) {
    let p = (0..a.pressure().len())
        .filter(|i| a.pressure()[*i] != b.pressure()[*i])
        .collect();
    let u = (0..a.velocity().len())
        .filter(|i| a.velocity()[*i] != b.velocity()[*i])
        .collect();
    (p, u)
}

/// (c) **A causal cone of one hop per tick.** Two points of the 6×6 torus at `ν = 1/3` that differ
/// at one vertex's pressure, on a vortical, compressed background (so the turn, the resistance and
/// the transport all act), run through every phase: after `t` ticks they differ only within graph
/// distance `t` of that vertex, on vertices and on both ends of every edge.
#[test]
fn a_change_moves_at_most_one_hop_per_tick() {
    let medium = medium(&[6, 6], Fibre::Real, rat(1, 3));
    let torus = medium.torus().clone();
    let source = torus.vertex(&[2, 3]);
    // Start at the last two transport colours, so the run meets transport, faces and shears.
    let mut a = generic(&medium, 3, 3);
    let mut pressure = a.pressure().to_vec();
    pressure[source] += rat(1, 2);
    let mut b = FluidState::at(pressure, a.velocity().to_vec(), 3);
    for t in 1..=6usize {
        let phase = medium.phase(a.clock());
        a = medium.tick(&a).unwrap().next;
        b = medium.tick(&b).unwrap().next;
        let (vertices, edges) = changed(&a, &b);
        assert!(vertices.iter().all(|v| torus.distance(source, *v) <= t));
        for edge in &edges {
            let (tail, head) = torus.edge_ends(*edge);
            assert!(torus.distance(source, tail) <= t && torus.distance(source, head) <= t);
        }
        let reach = vertices
            .iter()
            .map(|v| torus.distance(source, *v))
            .max()
            .unwrap_or(0);
        println!(
            "(c) tick {t} {phase:?}: the change covers {} vertices (reach {reach}) and {} edges, all within {t} hops; carrier {} digits",
            vertices.len(),
            edges.len(),
            carrier(&a)
        );
    }
}

/// (c) **A sound pulse from rest moves one hop per turn of the clock, exactly.** Only the shears
/// move it at rest; the front attains distance `n` after `n` turns.
#[test]
fn a_pulse_reaches_one_hop_per_turn() {
    let medium = medium(&[6, 6], Fibre::Real, rat(1, 3));
    let torus = medium.torus().clone();
    let source = torus.vertex(&[2, 3]);
    let mut state = pulse(&medium, source);
    for turn in 1..=2usize {
        for _ in 0..medium.turn() {
            state = medium.tick(&state).unwrap().next;
        }
        let reach = (0..torus.vertices())
            .filter(|v| !state.pressure()[*v].is_zero())
            .map(|v| torus.distance(source, v))
            .max()
            .unwrap();
        assert_eq!(reach, turn);
        println!("(c) turn {turn}: the pulse reaches {reach} hops");
    }
}

/// (c) **The whole-complex midpoint has no cone.** The acoustic Holon of the same medium
/// ([`WaveChain::holon`]) advanced once by its exact midpoint from a pressure pulse at rest reaches
/// every vertex of the 4×4 torus. One shear tick reaches only the pulse's four neighbours: at this
/// Courant number (`h²β = 2`) the pulse's own vertex returns exactly to zero, `1 − 2d h² K/ρ₀ = 0`.
#[test]
fn the_whole_midpoint_reaches_every_vertex_in_one_tick() {
    let medium = medium(&[4, 4], Fibre::Real, Rat::zero());
    let start = pulse(&medium, 0);
    let staggered = medium.tick(&start).unwrap().next;
    let near: Vec<usize> = (0..16)
        .filter(|v| !staggered.pressure()[*v].is_zero())
        .collect();
    assert_eq!(near.len(), 4);
    assert!(near.iter().all(|v| medium.torus().distance(0, *v) == 1));
    let chain = medium.chain();
    let law = ReferenceHolon::new(HolonLaw::holon(chain).clone(), rat(1, 2), Scheme::Midpoint).unwrap();
    let configuration = chain.configuration(start.wave()).unwrap();
    let advance = law
        .advance(&HolonState::new(configuration), &vec![Rat::zero(); 16])
        .unwrap();
    assert!(advance.balance.is_exact());
    let reached = advance.state.configuration[..16]
        .iter()
        .filter(|q| !q.is_zero())
        .count();
    assert_eq!(reached, 16);
    println!(
        "(c) one tick from a pulse: the shears reach {} of 16 vertices, the whole midpoint {reached} of 16",
        near.len()
    );
}

/// (d) **The medium drives a ring through a vertex's pressure port.** The loaded ring is refused
/// by the Holarchy owner; the linear LC ring joins. On the 6×6 torus at `ν = 1/3`, a pulse two hops
/// from the port: on each shear tick the Holarchy's advance equals its parts' (checked inside the
/// tick), the interface power cancels and the joint energy closes; the ring stays exactly at rest
/// until the cone reaches the port, on the second turn's shears; the volume `Σp/K + x_ring` is exact.
#[test]
fn the_medium_drives_a_ring_through_its_pressure_port() {
    let medium = medium(&[6, 6], Fibre::Real, rat(1, 3));
    let torus = medium.torus().clone();
    let port_vertex = torus.vertex(&[0, 0]);
    let loaded = LoadedParametron::new(
        ExactRatMatrix::identity(2).unwrap(),
        ExactRatMatrix::identity(2).unwrap(),
        ExactRatMatrix::zero(2, 2).unwrap(),
        SymmetricQuartic::new(Rat::one()).unwrap(),
        Rat::one(),
    )
    .unwrap()
    .holon()
    .unwrap();
    match PressurePort::attach(&medium, vec![port_vertex], loaded) {
        Err(FluidError::Holon(HolonError::Unsupported { what, .. })) => {
            assert_eq!(what, "joining loaded quartic elements");
            println!("(d) the loaded ring is refused: {what}");
        }
        other => panic!("the loaded ring must be refused at the join: {other:?}"),
    }
    let ring = Parametron::lc(&rat(1, 2), &Rat::one())
        .unwrap()
        .holon(&ExactRatMatrix::new(vec![vec![rat(1, 4)]]).unwrap())
        .unwrap();
    let port = PressurePort::attach(&medium, vec![port_vertex], ring).unwrap();
    let silent = vec![Rat::zero(); torus.vertices()];
    let source = torus.vertex(&[2, 0]);
    assert_eq!(torus.distance(source, port_vertex), 2);
    let mut state = pulse(&medium, source);
    let mut ring_state = HolonState::new(vec![Rat::zero(), Rat::zero()]);
    let storage = |x: &[Rat]| {
        port.bank_law()
            .holon()
            .port_holon()
            .storage_energy(x)
            .unwrap()
    };
    let volume = |s: &FluidState, x: &HolonState| -> Rat {
        s.pressure().iter().sum::<Rat>() + &x.configuration[0]
    };
    let start_volume = volume(&state, &ring_state);
    for t in 0..(medium.turn() + 3) {
        let ported = medium
            .tick_with_port(&state, &port, &ring_state, &silent)
            .unwrap();
        let tick = ported.tick;
        check_receipt(&medium, &state, &tick);
        assert!(ported.arrival.is_zero());
        if let Some(ring) = ported.bank {
            assert!(ring.balance().is_exact());
            assert!((&tick.balance.port + &ring.balance().port).is_zero());
            let joint = &tick.balance.stored_change + &ring.balance().stored_change;
            assert_eq!(
                joint,
                -(&tick.balance.dissipated + &ring.balance().dissipated)
                    + &tick.divergence_work
                    + &tick.balance.discretization_defect
            );
            ring_state = ring.into_state();
        } else {
            assert!(tick.balance.port.is_zero());
        }
        let energy = storage(&ring_state.configuration);
        if t < medium.turn() {
            assert!(energy.is_zero());
        } else {
            assert!(energy.is_positive());
        }
        assert_eq!(volume(&tick.next, &ring_state), start_volume);
        println!(
            "(d) tick {t} {:?}: ring storage {energy}, port power into the medium {}",
            tick.phase, tick.balance.port
        );
        state = tick.next;
    }
}

/// (e) **The helicity pairing.** On the 4×4×4 torus the cubical cup product satisfies Leibniz on
/// the closed complex (`Σ α ⌣ dα = Σ dα ⌣ α`) and is gauge invariant (`H(α + dφ) = H(α)`), so the
/// shears never move it; the face ticks do, and the per-tick readings say whether it is conserved.
#[test]
fn helicity_is_read_and_the_shears_keep_it() {
    let torus = CubicalTorus::new(vec![4, 4, 4]).unwrap();
    let alpha = field(torus.edges(), 5);
    let curl = vorticity(torus.complex(), &alpha).unwrap();
    let helicity = torus.helicity(&alpha).unwrap();
    assert_eq!(torus.cup_two_one(&curl, &alpha).unwrap(), helicity);
    let phi = field(torus.vertices(), 9);
    let gradient = torus.incidence(1).unwrap().grad(&phi).unwrap();
    assert_eq!(torus.helicity(&add(&alpha, &gradient)).unwrap(), helicity);
    assert!(!helicity.is_zero());
    println!("(e) the pairing: H(α) = {helicity} = Σ dα ⌣ α = H(α + dφ)");

    let medium = medium(&[4, 4, 4], Fibre::Real, Rat::zero());
    // From clock 0 the turn is: shears, six transport colours, six face colours. Start at the
    // shears, then go straight to the first face colours.
    let mut state = FluidState::new(vec![Rat::zero(); torus.vertices()], alpha);
    let mut readings = vec![(Phase::Shears, medium.helicity(state.velocity(), 0).unwrap())];
    for clock in [0u64, 7, 13, 8] {
        state = FluidState::at(state.pressure().to_vec(), state.velocity().to_vec(), clock);
        let tick = medium.tick(&state).unwrap();
        check_receipt(&medium, &state, &tick);
        let after = medium.helicity(tick.next.velocity(), 0).unwrap();
        if tick.phase == Phase::Shears {
            assert_eq!(after, readings.last().unwrap().1);
        }
        readings.push((tick.phase, after));
        state = tick.next;
    }
    let conserved = readings.windows(2).all(|pair| pair[0].1 == pair[1].1);
    assert!(!conserved);
    println!("(e) ideal 3-D flow, helicity after each tick: {readings:?}; conserved: {conserved}");
}

/// **The complex fibre keeps its signed, indefinite exchange.** The face block's frozen complex
/// Lamb operator has an active part whose symmetric form is indefinite exactly when the imaginary
/// vorticity is nonzero (and zero on a real operand); one turn on the 4×4 torus closes every tick
/// with the exchange booked, its value checked inside each face block against
/// `complex::energy_exchange`.
#[test]
fn the_complex_fibre_keeps_its_signed_exchange() {
    let lamb = |omega: &Rat| {
        matrix(FACE_EDGES, FACE_EDGES, |r, c| {
            omega * integer(LAMB[r][c]) / integer(4)
        })
    };
    let signed = complexify(&[rat(1, 3), rat(-2, 5)], lamb).unwrap();
    let symmetric = signed.add(&signed.transpose().unwrap()).unwrap();
    let inertia = ActiveRelation::new(symmetric).unwrap().inertia();
    assert!(inertia.positive > 0 && inertia.negative > 0);
    let real = complexify(&[rat(1, 3), Rat::zero()], lamb).unwrap();
    assert!(
        real.add(&real.transpose().unwrap())
            .unwrap()
            .entries()
            .iter()
            .all(Zero::is_zero)
    );
    println!("(complex) the exchange relation's inertia: {inertia:?}");

    let medium = medium(&[4, 4], Fibre::Complex, Rat::zero());
    let mut state = generic(&medium, 4, 0);
    let mut exchanged = Vec::new();
    for _ in 0..medium.turn() {
        let tick = medium.tick(&state).unwrap();
        check_receipt(&medium, &state, &tick);
        if let Phase::Faces(_) = tick.phase {
            exchanged.push(tick.exchange.clone());
        }
        println!(
            "(complex) tick {} {:?}: stored {} = exchange {} + divergence work {} + staggering work {}",
            state.clock(),
            tick.phase,
            tick.balance.stored_change,
            tick.exchange,
            tick.divergence_work,
            tick.balance.discretization_defect
        );
        state = tick.next;
    }
    assert!(exchanged.iter().any(|x| !x.is_zero()));
}
