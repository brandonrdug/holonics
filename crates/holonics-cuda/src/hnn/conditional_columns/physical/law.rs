//! Native physical equations at their actual codecs. The scalar type denotes
//! device operations; these functions never evaluate a future primal on host.
use super::*;
use holonics::hnn::field::End;
use holonics::hnn::propagation::Operands;
use holonics::hnn::propagation::TickBalance;
use holonics::hnn::ring::{ResonatorOperands, ResonatorRemainders, ResonatorStep};
use holonics::hnn::word::RecordedTick;
use holonics::hnn::word::kept::Kept;
use holonics::hnn::word::realization::{
    PhysicalSectionOutput, PhysicalSectionPacket, SectionCirculation, SectionDrive,
    SectionLastCrossing, SectionRemainders,
};
use holonics::hnn::word::variation::ConditionalColumnImage;
use holonics::hnn::word::{EndChange, FieldBalance, Resonance};
use num_traits::ToPrimitive;

type Decoded = BTreeMap<usize, Rat>;
fn read(s: &Scalar, d: &Decoded) -> Rat {
    d[&s.id].clone()
}
fn read_vec(xs: &[Scalar], d: &Decoded) -> Vec<Rat> {
    xs.iter().map(|x| read(x, d)).collect()
}
fn zero_vec(z: &Scalar, n: usize) -> Vec<Scalar> {
    vec![z.c(Rat::zero()); n]
}

#[derive(Clone)]
struct Point {
    storage: Vec<Vec<Scalar>>,
    arrivals: Vec<[Vec<Scalar>; 2]>,
    states: Vec<[Vec<Scalar>; 2]>,
    loaded: Vec<Option<[Vec<Scalar>; 2]>>,
    phases: Vec<Option<usize>>,
}
impl Point {
    fn of(z: &Scalar, p: &EndChange, mutable: bool) -> Self {
        let row = |kind, r, side, x: &[Rat]| {
            x.iter()
                .enumerate()
                .map(|(i, x)| {
                    if mutable {
                        z.input(resident::Ingress::Point(kind, r, side, i), x)
                    } else {
                        z.c(x.clone())
                    }
                })
                .collect()
        };
        Self {
            storage: p
                .storage
                .iter()
                .enumerate()
                .map(|(r, x)| row(0, r, 0, x))
                .collect(),
            arrivals: p
                .arrivals
                .iter()
                .enumerate()
                .map(|(r, x)| [row(1, r, 0, &x[0]), row(1, r, 1, &x[1])])
                .collect(),
            states: p
                .states
                .iter()
                .enumerate()
                .map(|(r, x)| [row(2, r, 0, &x[0]), row(2, r, 1, &x[1])])
                .collect(),
            loaded: p
                .resonators
                .iter()
                .enumerate()
                .map(|(r, x)| {
                    x.as_ref()
                        .map(|x| [row(3, r, 0, &x[0]), row(3, r, 1, &x[1])])
                })
                .collect(),
            phases: p.resonator_phases.clone(),
        }
    }
    fn values(&self) -> Vec<Scalar> {
        self.storage
            .iter()
            .chain(self.arrivals.iter().flatten())
            .chain(self.states.iter().flatten())
            .chain(self.loaded.iter().flatten().flatten())
            .flatten()
            .cloned()
            .collect()
    }
    fn decode(&self, d: &Decoded) -> EndChange {
        EndChange {
            storage: self.storage.iter().map(|x| read_vec(x, d)).collect(),
            arrivals: self
                .arrivals
                .iter()
                .map(|p| p.each_ref().map(|x| read_vec(x, d)))
                .collect(),
            states: self
                .states
                .iter()
                .map(|p| p.each_ref().map(|x| read_vec(x, d)))
                .collect(),
            resonators: self
                .loaded
                .iter()
                .map(|p| p.as_ref().map(|p| p.each_ref().map(|x| read_vec(x, d))))
                .collect(),
            resonator_phases: self.phases.clone(),
        }
    }
}
#[derive(Clone)]
struct Fibres {
    anchors: Vec<Vec<Scalar>>,
    storage: Vec<Vec<Scalar>>,
    drive: Vec<Vec<Scalar>>,
    solves: Vec<Vec<Scalar>>,
    arrivals: Vec<[Vec<Scalar>; 2]>,
    states: Vec<[Vec<Scalar>; 2]>,
    continuing: bool,
}
impl Fibres {
    fn of(z: &Scalar, f: &SectionRemainders) -> Self {
        let row = |kind, r, side, x: &[Rat]| {
            x.iter()
                .enumerate()
                .map(|(i, x)| z.input(resident::Ingress::Fibre(kind, r, side, i), x))
                .collect()
        };
        Self {
            anchors: f
                .anchors
                .iter()
                .enumerate()
                .map(|(r, x)| row(0, r, 0, x))
                .collect(),
            storage: f
                .storage
                .iter()
                .enumerate()
                .map(|(r, x)| row(1, r, 0, x))
                .collect(),
            drive: f
                .element_drive
                .iter()
                .enumerate()
                .map(|(r, x)| row(2, r, 0, x))
                .collect(),
            solves: f
                .solves
                .iter()
                .enumerate()
                .map(|(r, x)| row(3, r, 0, x))
                .collect(),
            arrivals: f
                .arrivals
                .iter()
                .enumerate()
                .map(|(r, x)| [row(4, r, 0, &x[0]), row(4, r, 1, &x[1])])
                .collect(),
            states: f
                .states
                .iter()
                .enumerate()
                .map(|(r, x)| [row(5, r, 0, &x[0]), row(5, r, 1, &x[1])])
                .collect(),
            continuing: f.solves_continuing,
        }
    }
    fn values(&self) -> Vec<Scalar> {
        self.anchors
            .iter()
            .chain(&self.storage)
            .chain(&self.drive)
            .chain(&self.solves)
            .chain(self.arrivals.iter().flatten())
            .chain(self.states.iter().flatten())
            .flatten()
            .cloned()
            .collect()
    }
    fn decode(&self, d: &Decoded) -> SectionRemainders {
        SectionRemainders {
            anchors: self.anchors.iter().map(|x| read_vec(x, d)).collect(),
            storage: self.storage.iter().map(|x| read_vec(x, d)).collect(),
            element_drive: self.drive.iter().map(|x| read_vec(x, d)).collect(),
            solves: self.solves.iter().map(|x| read_vec(x, d)).collect(),
            arrivals: self
                .arrivals
                .iter()
                .map(|p| p.each_ref().map(|x| read_vec(x, d)))
                .collect(),
            states: self
                .states
                .iter()
                .map(|p| p.each_ref().map(|x| read_vec(x, d)))
                .collect(),
            solves_continuing: self.continuing,
        }
    }
}

#[derive(Clone)]
struct Loaded {
    drive: Vec<Scalar>,
    input: [Vec<Scalar>; 2],
    right: Vec<Scalar>,
    output: Vec<Scalar>,
    state: [Vec<Scalar>; 2],
    rate: Vec<Scalar>,
    remainder: [Vec<Scalar>; 3],
    phase: usize,
    // before, after, pump, port, dissipation, integration, chart, split,
    // chart bound, split bound, total bound
    power: [Scalar; 11],
}
impl Loaded {
    fn values(&self) -> Vec<Scalar> {
        self.drive
            .iter()
            .chain(self.input.iter().flatten())
            .chain(&self.right)
            .chain(&self.output)
            .chain(self.state.iter().flatten())
            .chain(&self.rate)
            .chain(self.remainder.iter().flatten())
            .chain(&self.power)
            .cloned()
            .collect()
    }
    fn fold(&mut self, next: &Self) {
        let before = self.power[0].clone();
        let mut sums = next.power.clone();
        for i in 2..11 {
            sums[i] = self.power[i].add(&next.power[i]);
        }
        *self = next.clone();
        self.power = sums;
        self.power[0] = before;
    }
    fn decode(&self, d: &Decoded) -> ResonatorStep {
        ResonatorStep {
            drive: read_vec(&self.drive, d),
            input: self.input.each_ref().map(|x| read_vec(x, d)),
            right: read_vec(&self.right, d),
            output: read_vec(&self.output, d),
            phase: self.phase,
            before: read(&self.power[0], d),
            after: read(&self.power[1], d),
            pump: read(&self.power[2], d),
            port: read(&self.power[3], d),
            dissipation: read(&self.power[4], d),
            integration: read(&self.power[5], d),
            chart: read(&self.power[6], d),
            split: read(&self.power[7], d),
            state: self.state.each_ref().map(|x| read_vec(x, d)),
            rate: read_vec(&self.rate, d),
            chart_bound: read(&self.power[8], d),
            split_bound: read(&self.power[9], d),
            bound: read(&self.power[10], d),
            remainders: ResonatorRemainders {
                rate: read_vec(&self.remainder[0], d),
                state: [
                    read_vec(&self.remainder[1], d),
                    read_vec(&self.remainder[2], d),
                ],
            },
        }
    }
}

fn energy(z: &Scalar, c: &ExactRatMatrix, k: &ExactRatMatrix, state: &[Vec<Scalar>; 2]) -> Scalar {
    quadratic(z, c, &state[1])
        .add(&quadratic(z, k, &state[0]))
        .scale(&Rat::new(1.into(), 2.into()))
}
fn global(z: &Scalar, ops: &Operands, p: &Point) -> Scalar {
    let rings = ops
        .rings()
        .iter()
        .zip(&p.storage)
        .map(|(r, s)| dot(z, s, s).scale(r.admittance()));
    let waves = ops.contacts().iter().zip(&p.arrivals).map(|(c, a)| {
        dot(z, &a[0], &a[0])
            .add(&dot(z, &a[1], &a[1]))
            .scale(c.conductance())
    });
    let stored = ops.contacts().iter().zip(&p.states).map(|(c, s)| {
        let (capacity, k, _) = c.forms();
        energy(z, capacity, k, s)
    });
    sum(z, rings.chain(waves))
        .scale(&(ops.step() / integer(4)))
        .add(&sum(z, stored))
}
fn split_energy(z: &Scalar, quant: &[Scalar], raw: &[Scalar], unit: &Rat) -> (Scalar, Scalar) {
    (
        dot(z, quant, quant).sub(&dot(z, raw, raw)),
        l1(z, &add(quant, raw)).scale(unit),
    )
}
fn matrix_norm(m: &ExactRatMatrix) -> Rat {
    (0..m.rows())
        .map(|i| {
            (0..m.columns())
                .map(|j| m.get(i, j).expect("shape").abs())
                .sum()
        })
        .max()
        .unwrap_or_else(Rat::zero)
}
fn solve_matrix(r: &ResonatorOperands, phase: usize) -> Result<ExactRatMatrix, HnnError> {
    // Extract immutable executed coefficients; this performs no primal tick.
    let n = r.width();
    let columns = (0..n)
        .map(|j| {
            let mut b = vec![Rat::zero(); n];
            b[j] = integer(1);
            r.solve(phase, &b)
        })
        .collect::<Result<Vec<_>, _>>()?;
    ExactRatMatrix::new(
        (0..n)
            .map(|i| (0..n).map(|j| columns[j][i].clone()).collect())
            .collect(),
    )
    .map_err(Into::into)
}
fn loaded(
    z: &Scalar,
    r: &ResonatorOperands,
    tick: usize,
    drive: Vec<Scalar>,
    state: &[Vec<Scalar>; 2],
    remainder: &[Vec<Scalar>; 3],
    unit: Option<&Rat>,
) -> Result<Loaded, HnnError> {
    if r.material().saturation().is_some() {
        return refuse(
            "resident physical sections currently lower linear loaded rings; nonlinear laws require their own exact join",
        );
    }
    let h = r.hop();
    let phase = r.phase_at(tick);
    let previous = r.phase_at(tick.saturating_sub(1));
    let (c, _, d) = r.material().forms();
    let k = r.stiffness(phase);
    let prior = r.stiffness(previous);
    let right = sub(
        &add(
            &scale(&apply(z, c, &state[1]), &integer(2)),
            &scale(&drive, h),
        ),
        &scale(&apply(z, k, &state[0]), h),
    );
    let raw_rate = apply(z, &solve_matrix(r, phase)?, &right);
    let (rate, rate_rem) = split(&raw_rate, &remainder[0], unit);
    let raw = [
        add(&state[0], &scale(&rate, h)),
        sub(&scale(&rate, &integer(2)), &state[1]),
    ];
    let (u, ur) = split(&raw[0], &remainder[1], unit);
    let (w, wr) = split(&raw[1], &remainder[2], unit);
    let next = [u, w];
    let before = energy(z, c, prior, state);
    let after = energy(z, c, k, &next);
    let pump = quadratic(z, &k.subtract(prior)?, &state[0]).scale(&Rat::new(1.into(), 2.into()));
    let output = sub(&drive, &scale(&rate, &(integer(2) / r.admittance())));
    let port = dot(z, &drive, &drive)
        .sub(&dot(z, &output, &output))
        .scale(&(h * r.admittance() / integer(4)));
    let dissipation = quadratic(z, d, &rate).scale(h);
    let chart = dot(z, &rate, &sub(&apply(z, r.operator(phase), &rate), &right));
    let split_term = after.sub(&energy(z, c, k, &raw));
    let unit = unit.cloned().unwrap_or_else(Rat::zero);
    let chart_bound = l1(z, &rate).mul(
        &sup(z, &right)
            .scale(&r.certificate(phase))
            .add(&z.c(r.operator_norm(phase) * &unit)),
    );
    let split_bound = l1(z, &apply(z, c, &add(&next[1], &raw[1])))
        .add(&l1(z, &apply(z, k, &add(&next[0], &raw[0]))))
        .scale(&(&unit / integer(2)));
    let bound = chart_bound.add(&split_bound);
    after.sub(&before).equal(
        &pump
            .add(&port)
            .sub(&dissipation)
            .add(&chart)
            .add(&split_term),
    );
    chart.abs().at_most(&chart_bound);
    split_term.abs().at_most(&split_bound);
    Ok(Loaded {
        drive,
        input: state.clone(),
        right,
        output,
        state: next,
        rate,
        remainder: [rate_rem, ur, wr],
        phase,
        power: [
            before,
            after,
            pump,
            port,
            dissipation,
            z.c(Rat::zero()),
            chart,
            split_term,
            chart_bound,
            split_bound,
            bound,
        ],
    })
}

pub(super) struct Section {
    z: Scalar,
    point: Point,
    fibres: Fibres,
    before: Point,
    anchors: Vec<Vec<Scalar>>,
    midpoints: Vec<Vec<Scalar>>,
    contrasts: Vec<Vec<Scalar>>,
    contact_midpoints: Vec<Vec<Scalar>>,
    loaded: Vec<Option<Loaded>>,
    tick: [Scalar; 10],
    field: [Scalar; 24],
    circulation: [Scalar; 5],
    incident: Scalar,
    absorbed: Vec<Scalar>,
    reflected: Vec<Scalar>,
    last_circulation: [Scalar; 5],
    centers: Vec<Vec<Scalar>>,
    radii: Vec<Vec<Scalar>>,
    peak: Scalar,
    ticks: usize,
    recorded: usize,
    coordinate: usize,
    station: Option<station::Samples>,
}

impl Section {
    pub(super) fn compile(packet: &PhysicalSectionPacket<'_>) -> Result<Self, HnnError> {
        let z = root();
        let point = Point::of(&z, packet.opening(), true);
        let fibres = Fibres::of(&z, packet.remainders());
        let zero = z.c(Rat::zero());
        let recording = packet.recording();
        let centers = packet
            .panel()
            .centers()
            .iter()
            .enumerate()
            .map(|(j, x)| {
                x.iter()
                    .enumerate()
                    .map(|(i, x)| z.input(resident::Ingress::Center(j, i), x))
                    .collect()
            })
            .collect();
        let radii = packet
            .panel()
            .radii()
            .iter()
            .enumerate()
            .map(|(j, x)| {
                x.iter()
                    .enumerate()
                    .map(|(i, x)| z.input(resident::Ingress::Radius(j, i), x))
                    .collect()
            })
            .collect();
        let mut section = Self {
            z: z.clone(),
            before: point.clone(),
            point,
            fibres,
            anchors: Vec::new(),
            midpoints: Vec::new(),
            contrasts: Vec::new(),
            contact_midpoints: Vec::new(),
            loaded: vec![None; packet.resonators().len()],
            tick: std::array::from_fn(|_| zero.clone()),
            field: std::array::from_fn(|_| zero.clone()),
            circulation: std::array::from_fn(|_| zero.clone()),
            incident: zero.clone(),
            absorbed: Vec::new(),
            reflected: Vec::new(),
            last_circulation: std::array::from_fn(|_| zero.clone()),
            centers,
            radii,
            peak: zero,
            ticks: packet.ticks(),
            recorded: recording.ring(),
            coordinate: recording.coordinate(),
            station: station::Samples::new(packet),
        };
        let mut remainders: Vec<_> = packet
            .resonators()
            .iter()
            .enumerate()
            .map(|(ring, r)| {
                r.as_ref().map(|r| {
                    let values = [
                        &r.remainders.rate,
                        &r.remainders.state[0],
                        &r.remainders.state[1],
                    ];
                    std::array::from_fn(|k| {
                        values[k]
                            .iter()
                            .enumerate()
                            .map(|(i, x)| {
                                z.input(resident::Ingress::LoadedRemainder(ring, k, i), x)
                            })
                            .collect()
                    })
                })
            })
            .collect();
        for t in 0..packet.ticks() {
            section.step(packet, t, &mut remainders)?;
        }
        Ok(section)
    }

    fn step(
        &mut self,
        p: &PhysicalSectionPacket<'_>,
        local: usize,
        remainders: &mut [Option<[Vec<Scalar>; 3]>],
    ) -> Result<(), HnnError> {
        let scalar = self.z.clone();
        let z = &scalar;
        let ops = p.operands();
        let h = ops.step();
        let half = h / integer(2);
        let quarter = h / integer(4);
        let zero = z.c(Rat::zero());
        let unit = ops.lattice().map(|l| l.transient().unit());
        let q = unit.clone().unwrap_or_else(Rat::zero);
        let tick = p
            .opened_at()
            .checked_add(local)
            .ok_or(HnnError::CountOverflow)?;
        let before = self.point.clone();
        let before_power = global(z, ops, &before);
        let mut anchors = Vec::new();
        let mut contrasts = Vec::new();
        let mut waves = Vec::new();
        let mut outgoing: Vec<Vec<Vec<Scalar>>> = Vec::new();
        let mut junction = Vec::new();
        let mut bounds = Vec::new();
        for (r, ring) in ops.rings().iter().enumerate() {
            let mut inputs = vec![before.storage[r].clone()];
            inputs.extend(
                ops.incident(r)
                    .iter()
                    .map(|a| before.arrivals[*a][ops.end_slot(*a, r)].clone()),
            );
            let participate = |weights: &[Rat]| {
                (0..ring.width())
                    .map(|i| sum(z, inputs.iter().zip(weights).map(|(x, w)| x[i].scale(w))))
                    .collect::<Vec<_>>()
            };
            let (anchor, rem) = split(
                &participate(ops.weights(r)),
                &self.fibres.anchors[r],
                unit.as_ref(),
            );
            self.fibres.anchors[r] = rem;
            if unit.is_some() {
                let exact = participate(ops.exact_weights(r));
                let total = ring.admittance()
                    + ops
                        .incident(r)
                        .iter()
                        .map(|a| ops.contacts()[*a].conductance())
                        .sum::<Rat>();
                junction.push(dot(z, &anchor, &sub(&anchor, &exact)).scale(&(h * &total)));
                let largest = inputs
                    .iter()
                    .map(|x| sup(z, x))
                    .fold(zero.clone(), |m, x| m.max(&x));
                bounds.push(
                    l1(z, &anchor)
                        .mul(
                            &largest
                                .scale(ops.junction_certificate(r))
                                .add(&z.c(q.clone())),
                        )
                        .scale(&(h * &total)),
                );
            }
            waves.push(sub(&scale(&anchor, &integer(2)), &before.storage[r]));
            contrasts.push(sub(&anchor, &before.storage[r]));
            outgoing.push(
                inputs
                    .iter()
                    .skip(1)
                    .map(|x| sub(&scale(&anchor, &integer(2)), x))
                    .collect(),
            );
            anchors.push(anchor);
        }
        let mut resist = Vec::new();
        let mut contrast = Vec::new();
        let mut element_chart = Vec::new();
        let mut element_split = Vec::new();
        let mut loaded_port = Vec::new();
        let mut loaded_split = Vec::new();
        let mut midpoints = Vec::new();
        let mut resonator_terms: [Vec<Scalar>; 9] = std::array::from_fn(|_| Vec::new());
        let incident = match p.drive() {
            SectionDrive::Supplied(xs) => z.input(resident::Ingress::Pressure(local), &xs[local]),
            SectionDrive::FreeTermination => zero.clone(),
        };
        let mut circulation: Option<[Scalar; 5]> = None;
        for (r, ring) in ops.rings().iter().enumerate() {
            let driven = apply(z, ring.contrast(), &contrasts[r]);
            let operand = add(&scale(&waves[r], &integer(2)), &driven);
            let raw = sub(&apply(z, &ring.solve()?, &operand), &waves[r]);
            let midpoint = scale(&add(&waves[r], &raw), &Rat::new(1.into(), 2.into()));
            resist
                .push(quadratic(z, ring.passive(), &midpoint).scale(&(&half * ring.admittance())));
            contrast.push(dot(z, &midpoint, &driven).scale(&(&half * ring.admittance())));
            if let Some(chart) = ring.chart() {
                let residual = sub(
                    &sub(&sub(&raw, &waves[r]), &apply(z, ring.element(), &midpoint)),
                    &driven,
                );
                element_chart
                    .push(dot(z, &midpoint, &residual).scale(&(&half * ring.admittance())));
                bounds.push(
                    l1(z, &midpoint)
                        .mul(&sup(z, &operand))
                        .scale(&(&half * ring.admittance() * &chart.certificate)),
                );
            }
            match (&ops.resonators()[r], &before.loaded[r]) {
                (Some(resonator), Some(state)) => {
                    let (drive, drive_rem) = if r == self.recorded {
                        let mut drive = zero_vec(z, resonator.width());
                        drive[self.coordinate] = incident.clone();
                        (drive, self.fibres.drive[r].clone())
                    } else {
                        split(&raw, &self.fibres.drive[r], unit.as_ref())
                    };
                    self.fibres.drive[r] = drive_rem;
                    let state_unit = if r == self.recorded {
                        p.recording().lattice().map(|l| l.unit())
                    } else {
                        unit.clone()
                    };
                    let rem = remainders[r].as_ref().ok_or(HnnError::CountOverflow)?;
                    let rem: [Vec<Scalar>; 3] = std::array::from_fn(|i| {
                        if rem[i].is_empty() {
                            zero_vec(z, resonator.width())
                        } else {
                            rem[i].clone()
                        }
                    });
                    let step = loaded(
                        z,
                        resonator,
                        tick,
                        drive.clone(),
                        state,
                        &rem,
                        state_unit.as_ref(),
                    )?;
                    let (next, next_rem) =
                        split(&step.output, &self.fibres.storage[r], unit.as_ref());
                    let (ep, eb) = if r == self.recorded {
                        (zero.clone(), zero.clone())
                    } else {
                        split_energy(z, &drive, &raw, &q)
                    };
                    let (lp, lb) = split_energy(z, &next, &step.output, &q);
                    let factor = &quarter * ring.admittance();
                    element_split.push(ep.scale(&factor));
                    loaded_split.push(lp.scale(&factor));
                    bounds.push(eb.add(&lb).scale(&factor));
                    loaded_port.push(step.power[3].neg());
                    if r == self.recorded {
                        let ie = incident.mul(&incident).scale(&factor);
                        let ae = dot(z, &raw, &raw).scale(&factor);
                        let re = dot(z, &step.output, &step.output).scale(&factor);
                        let work = ie.sub(&ae);
                        let port = ie.sub(&re);
                        port.equal(&step.power[3]);
                        circulation = Some([ie, ae, re, work, port]);
                        self.absorbed = raw.clone();
                        self.reflected = step.output.clone();
                    }
                    for (terms, i) in resonator_terms.iter_mut().zip([0, 1, 2, 3, 4, 5, 6, 7, 10]) {
                        terms.push(step.power[i].clone());
                    }
                    self.point.storage[r] = next;
                    self.fibres.storage[r] = next_rem;
                    self.point.loaded[r] = Some(step.state.clone());
                    self.point.phases[r] = Some(step.phase);
                    remainders[r] = Some(step.remainder.clone());
                    match &mut self.loaded[r] {
                        Some(fold) => fold.fold(&step),
                        None => self.loaded[r] = Some(step),
                    }
                }
                (None, None) => {
                    let (next, next_rem) = split(&raw, &self.fibres.storage[r], unit.as_ref());
                    let (power, bound) = split_energy(z, &next, &raw, &q);
                    let factor = &quarter * ring.admittance();
                    element_split.push(power.scale(&factor));
                    bounds.push(bound.scale(&factor));
                    self.point.storage[r] = next;
                    self.fibres.storage[r] = next_rem;
                }
                _ => {
                    return refuse(
                        "a physical section retains the complete actual loaded partition",
                    );
                }
            }
            midpoints.push(midpoint);
        }
        let mut transit_chart = Vec::new();
        let mut transit_split = Vec::new();
        let mut dissipation = Vec::new();
        let mut contact_midpoints = Vec::new();
        for (a, contact) in ops.contacts().iter().enumerate() {
            let (from, to) = contact.ends();
            let select = [
                p.field().contact(a).selection(End::From),
                p.field().contact(a).selection(End::To),
            ];
            let outgoing_at = |r: usize| {
                &outgoing[r][ops
                    .incident(r)
                    .iter()
                    .position(|b| *b == a)
                    .expect("native incidence")]
            };
            let from_wave = outgoing_at(from);
            let to_wave = outgoing_at(to);
            let alpha: [Vec<Scalar>; 2] = [
                select[0].iter().map(|i| from_wave[*i].clone()).collect(),
                select[1].iter().map(|i| to_wave[*i].clone()).collect(),
            ];
            let (c, k, d) = contact.forms();
            let state = &before.states[a];
            let right = sub(
                &add(
                    &scale(&sub(&alpha[0], &alpha[1]), h),
                    &scale(&apply(z, c, &state[1]), &integer(2)),
                ),
                &scale(&apply(z, k, &state[0]), h),
            );
            let image = apply(z, &contact.solve()?, &right);
            let [ss, us, ws] = contact.wave_scales(h);
            let solve_unit = unit.as_ref().map(|q| q * &ss);
            let (solved, solve_rem) = split(&image, &self.fibres.solves[a], solve_unit.as_ref());
            let omega = scale(&solved, &(contact.conductance() / (integer(2) * h)));
            let raw_state = [
                add(&state[0], &scale(&omega, h)),
                sub(&scale(&omega, &integer(2)), &state[1]),
            ];
            let mut raw_arrivals = [from_wave.clone(), to_wave.clone()];
            for i in 0..contact.width() {
                let exchange = solved[i].scale(&(integer(1) / h));
                raw_arrivals[0][select[0][i]] = alpha[0][i].sub(&exchange);
                raw_arrivals[1][select[1][i]] = alpha[1][i].add(&exchange);
            }
            let (af, afr) = split(&raw_arrivals[0], &self.fibres.arrivals[a][0], unit.as_ref());
            let (at, atr) = split(&raw_arrivals[1], &self.fibres.arrivals[a][1], unit.as_ref());
            let u_unit = unit.as_ref().map(|q| q * &us);
            let w_unit = unit.as_ref().map(|q| q * &ws);
            let (u, ur) = split(&raw_state[0], &self.fibres.states[a][0], u_unit.as_ref());
            let (w, wr) = split(&raw_state[1], &self.fibres.states[a][1], w_unit.as_ref());
            let next_state = [u, w];
            let next_arrivals = [af, at];
            if let Some(chart) = contact.chart() {
                transit_chart.push(dot(
                    z,
                    &omega,
                    &sub(&apply(z, contact.operator(), &solved), &right),
                ));
                bounds.push(
                    l1(z, &omega).mul(
                        &sup(z, &right)
                            .scale(&chart.certificate)
                            .add(&z.c(matrix_norm(contact.operator()) * &q * &ss)),
                    ),
                );
            }
            if unit.is_some() {
                let mut power = energy(z, c, k, &next_state).sub(&energy(z, c, k, &raw_state));
                let stored = l1(z, &apply(z, c, &add(&next_state[1], &raw_state[1]))).scale(&ws);
                let stiff = l1(z, &apply(z, k, &add(&next_state[0], &raw_state[0]))).scale(&us);
                let mut bound = stored.add(&stiff).scale(&(&q / integer(2)));
                for i in 0..2 {
                    let (ep, eb) = split_energy(z, &next_arrivals[i], &raw_arrivals[i], &q);
                    let factor = &quarter * contact.conductance();
                    power = power.add(&ep.scale(&factor));
                    bound = bound.add(&eb.scale(&factor));
                }
                transit_split.push(power);
                bounds.push(bound);
            }
            dissipation.push(quadratic(z, d, &omega).scale(h));
            self.point.arrivals[a] = next_arrivals;
            self.point.states[a] = next_state;
            self.fibres.arrivals[a] = [afr, atr];
            self.fibres.states[a] = [ur, wr];
            self.fibres.solves[a] = solve_rem;
            contact_midpoints.push(omega);
        }
        // Anchors belong to this actual tick; J/E are still incoming here.
        if let Some(samples) = &mut self.station {
            samples.capture(
                z,
                p,
                local,
                &anchors,
                &before.states,
                &contact_midpoints,
                &self.centers,
                &self.radii,
            )?;
        }
        self.advance_columns(p, tick, &before, &contact_midpoints)?;
        let circulation = circulation.ok_or(HnnError::Unadmitted {
            reason: "the actual recorded ring participates in every resident section tick",
        })?;
        let boundary = circulation[3].clone();
        self.last_circulation = circulation.clone();
        self.incident = incident;
        for (sum, next) in self.circulation.iter_mut().zip(circulation) {
            *sum = sum.add(&next);
        }
        let jd = sum(z, junction);
        let ec = sum(z, element_chart);
        let es = sum(z, element_split);
        let tc = sum(z, transit_chart);
        let ts = sum(z, transit_split);
        let residual = jd.add(&ec).add(&es).add(&tc).add(&ts);
        let bound = sum(z, bounds);
        let after = global(z, ops, &self.point);
        let di = sum(z, dissipation);
        let ri = sum(z, resist);
        let co = sum(z, contrast);
        let lp = sum(z, loaded_port);
        let ls = sum(z, loaded_split);
        let tick_balance = [
            before_power.clone(),
            after.clone(),
            di.clone(),
            ri.clone(),
            co.clone(),
            lp.clone(),
            ls.clone(),
            boundary.clone(),
            residual.clone(),
            bound.clone(),
        ];
        after.equal(
            &before_power
                .sub(&di)
                .add(&ri)
                .add(&co)
                .add(&residual)
                .add(&lp)
                .add(&ls)
                .add(&boundary),
        );
        residual.add(&ls).abs().at_most(&bound);
        let [rb, ra, pump, port, rd, integ, rc, rs, rbound] = resonator_terms.map(|x| sum(z, x));
        let interconnection = port.add(&lp);
        let defects = residual.add(&ls);
        after.add(&ra).sub(&before_power).sub(&rb).equal(
            &di.neg()
                .add(&ri)
                .add(&co)
                .add(&defects)
                .add(&pump)
                .sub(&rd)
                .add(&integ)
                .add(&rc)
                .add(&rs)
                .add(&interconnection)
                .add(&boundary),
        );
        defects.add(&rc).add(&rs).abs().at_most(&bound.add(&rbound));
        let field = [
            before_power,
            after,
            di,
            ri,
            co,
            jd,
            ec,
            es,
            tc,
            ts,
            rb,
            ra,
            pump,
            port,
            rd,
            integ,
            rc,
            rs,
            lp,
            ls,
            boundary,
            interconnection,
            bound,
            rbound,
        ];
        if local == 0 {
            self.tick = tick_balance;
            self.field = field;
        } else {
            for i in 0..10 {
                if i == 1 {
                    self.tick[i] = tick_balance[i].clone();
                } else if i != 0 {
                    self.tick[i] = self.tick[i].add(&tick_balance[i]);
                }
            }
            for i in 0..24 {
                if i == 1 || i == 11 {
                    self.field[i] = field[i].clone();
                } else if i != 0 && i != 10 {
                    self.field[i] = self.field[i].add(&field[i]);
                }
            }
        }
        for value in self.point.values() {
            self.peak = self.peak.max(&value.bits());
        }
        self.before = before;
        self.anchors = anchors;
        self.midpoints = midpoints;
        self.contrasts = contrasts;
        self.contact_midpoints = contact_midpoints;
        Ok(())
    }

    fn advance_columns(
        &mut self,
        p: &PhysicalSectionPacket<'_>,
        clock: usize,
        before: &Point,
        omega: &[Vec<Scalar>],
    ) -> Result<(), HnnError> {
        let z = &self.z;
        let panel = p.panel();
        let op = panel.operator_at(clock)?;
        let ops = p.operands();
        let h = ops.step();
        let mut centers = Vec::new();
        let mut radii = Vec::new();
        for (j, (direction, forms)) in panel.directions().iter().zip(panel.forms()).enumerate() {
            let a = direction.contact;
            let contact = &ops.contacts()[a];
            let (from, to) = contact.ends();
            let state = &before.states[a];
            let om = &omega[a];
            let [dc, dk, dd] = forms;
            let right = sub(
                &sub(
                    &scale(&apply(z, dc, &sub(&state[1], om)), &integer(2)),
                    &scale(&apply(z, dd, om), h),
                ),
                &scale(
                    &apply(z, dk, &add(&state[0], &scale(om, &(h / integer(2))))),
                    h,
                ),
            );
            let dz = apply(z, &contact.solve()?, &right);
            let dw = scale(&dz, &(contact.conductance() / (integer(2) * h)));
            let mut forcing = Point::of(z, op.input_shape(), false);
            for row in &mut forcing.storage {
                *row = zero_vec(z, row.len());
            }
            for row in forcing.arrivals.iter_mut().chain(&mut forcing.states) {
                for x in row {
                    *x = zero_vec(z, x.len());
                }
            }
            for row in forcing.loaded.iter_mut().flatten() {
                for x in row {
                    *x = zero_vec(z, x.len());
                }
            }
            let selections = [
                p.field().contact(a).selection(End::From),
                p.field().contact(a).selection(End::To),
            ];
            for i in 0..contact.width() {
                let exchange = dz[i].scale(&(integer(1) / h));
                forcing.arrivals[a][0][selections[0][i]] = exchange.neg();
                forcing.arrivals[a][1][selections[1][i]] = exchange;
            }
            // `from` and `to` determine the native whole-state arrival shapes;
            // the selections above are admitted at precisely those ends.
            if forcing.arrivals[a][0].len() != ops.rings()[from].width()
                || forcing.arrivals[a][1].len() != ops.rings()[to].width()
            {
                return refuse("the native contact selection keeps both full arrival shapes");
            }
            forcing.states[a] = [scale(&dw, h), scale(&dw, &integer(2))];
            let b = forcing.values();
            let raw = add(&apply(z, op.signed(), &self.centers[j]), &b);
            let absolute = apply(z, op.absolute(), &self.radii[j]);
            let mut center = Vec::new();
            let mut radius = Vec::new();
            for i in 0..raw.len() {
                let cq = &panel.center_meshes()[j][i];
                let rq = &panel.radius_meshes()[j][i];
                if cq <= &Rat::zero() || rq <= &Rat::zero() {
                    return refuse("the actual native center and radius meshes remain positive");
                }
                let c = raw[i].div(&z.c(cq.clone())).nearest().scale(cq);
                let r = absolute[i]
                    .add(&raw[i].sub(&c).abs())
                    .div(&z.c(rq.clone()))
                    .ceil()
                    .scale(rq);
                z.c(Rat::zero()).at_most(&r);
                r.at_most(&z.c(panel.envelopes()[j][i].clone()));
                center.push(c);
                radius.push(r);
            }
            centers.push(center);
            radii.push(radius);
        }
        self.centers = centers;
        self.radii = radii;
        Ok(())
    }

    pub(super) fn outputs(&self) -> Vec<Scalar> {
        let mut all = self.point.values();
        all.extend(self.fibres.values());
        all.extend(self.before.values());
        for rows in [
            &self.anchors,
            &self.midpoints,
            &self.contrasts,
            &self.contact_midpoints,
            &self.centers,
            &self.radii,
        ] {
            all.extend(rows.iter().flatten().cloned());
        }
        for r in self.loaded.iter().flatten() {
            all.extend(r.values());
        }
        all.extend(
            self.tick
                .iter()
                .chain(&self.field)
                .chain(&self.circulation)
                .chain(&self.last_circulation)
                .cloned(),
        );
        all.extend(self.absorbed.iter().chain(&self.reflected).cloned());
        all.push(self.incident.clone());
        all.push(self.peak.clone());
        if let Some(samples) = &self.station {
            all.extend(samples.values());
        }
        let unique: BTreeMap<_, _> = all.into_iter().map(|s| (s.id, s)).collect();
        unique.into_values().collect()
    }
    pub(super) fn lower(&self, outputs: &[Scalar]) -> Result<LoweredArithmetic, HnnError> {
        let mut lowered = self.z.program.borrow().lower(outputs)?;
        if let Some(samples) = &self.station {
            lowered.host_bits = lowered
                .host_bits
                .checked_add(samples.host_bits()?)
                .ok_or(HnnError::CountOverflow)?;
        }
        Ok(lowered)
    }
    pub(super) fn decode_station(
        &self,
        outputs: &[Scalar],
        values: &[Rat],
        packet: &PhysicalSectionPacket<'_>,
    ) -> Result<Option<holonics::hnn::word::variation::gain::StationSectionSamples>, HnnError> {
        let Some(samples) = &self.station else {
            return Ok(None);
        };
        if outputs.len() != values.len() {
            return refuse("every selected station output returns exactly once");
        }
        let decoded = outputs
            .iter()
            .map(|x| x.id)
            .zip(values.iter().cloned())
            .collect();
        Ok(Some(samples.decode(packet, &decoded)?))
    }
    pub(super) fn clear_ingress(&self) {
        let mut program = self.z.program.borrow_mut();
        let ids: Vec<_> = program.inputs.iter().map(|(id, _)| *id).collect();
        for id in ids {
            program.initial[id] = Some(Rat::zero());
        }
    }
    pub(super) fn decode(
        &self,
        outputs: &[Scalar],
        values: Vec<Rat>,
        packet: &PhysicalSectionPacket<'_>,
    ) -> Result<PhysicalSectionOutput, HnnError> {
        if outputs.len() != values.len() {
            return refuse("every selected physical output is returned exactly once");
        }
        let d: Decoded = outputs.iter().map(|s| s.id).zip(values).collect();
        let last_tick = packet
            .opened_at()
            .checked_add(self.ticks)
            .and_then(|t| t.checked_sub(1))
            .ok_or(HnnError::CountOverflow)?;
        let t = |i| read(&self.tick[i], &d);
        let f = |i| read(&self.field[i], &d);
        let c = |i| read(&self.circulation[i], &d);
        let l = |i| read(&self.last_circulation[i], &d);
        let loaded = self
            .loaded
            .iter()
            .zip(packet.resonators())
            .map(|(step, open)| match (step, open) {
                (Some(step), Some(open)) => Ok(Some(Resonance {
                    open: open.open.clone(),
                    state: step.state.each_ref().map(|x| read_vec(x, &d)),
                    remainders: ResonatorRemainders {
                        rate: read_vec(&step.remainder[0], &d),
                        state: [
                            read_vec(&step.remainder[1], &d),
                            read_vec(&step.remainder[2], &d),
                        ],
                    },
                    steps: Kept::Folded {
                        count: self.ticks,
                        fold: Some(step.decode(&d)),
                    },
                })),
                (None, None) => Ok(None),
                _ => refuse("the physical result retains every declared loaded ring"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(PhysicalSectionOutput {
            end: self.point.decode(&d),
            remainders: self.fibres.decode(&d),
            resonators: loaded,
            last_crossing: SectionLastCrossing {
                before: self.before.decode(&d),
                anchors: self.anchors.iter().map(|x| read_vec(x, &d)).collect(),
                element_midpoints: self.midpoints.iter().map(|x| read_vec(x, &d)).collect(),
                element_contrasts: self.contrasts.iter().map(|x| read_vec(x, &d)).collect(),
                contact_midpoints: self
                    .contact_midpoints
                    .iter()
                    .map(|x| read_vec(x, &d))
                    .collect(),
            },
            last_partings: vec![None; self.point.states.len()],
            balance: TickBalance {
                before: t(0),
                after: t(1),
                dissipation: t(2),
                resist: t(3),
                contrast: t(4),
                loaded_port: t(5),
                loaded_split: t(6),
                boundary: t(7),
                residual: t(8),
                bound: t(9),
            },
            field_balance: FieldBalance {
                before: f(0),
                after: f(1),
                dissipation: f(2),
                resist: f(3),
                contrast: f(4),
                junction: f(5),
                element_chart: f(6),
                element_split: f(7),
                transit_chart: f(8),
                transit_split: f(9),
                resonator_before: f(10),
                resonator_after: f(11),
                pump: f(12),
                port: f(13),
                resonator_dissipation: f(14),
                resonator_integration: f(15),
                resonator_chart: f(16),
                resonator_split: f(17),
                loaded_port: f(18),
                loaded_split: f(19),
                boundary: f(20),
                interconnection: f(21),
                bound: f(22),
                resonator_bound: f(23),
            },
            circulation: SectionCirculation {
                count: self.ticks,
                first_tick: packet.opened_at(),
                kind: packet.drive().kind(),
                incident_energy: c(0),
                absorbed_energy: c(1),
                reflected_energy: c(2),
                work: c(3),
                port: c(4),
                last: RecordedTick {
                    tick: last_tick,
                    ring: self.recorded,
                    coordinate: self.coordinate,
                    kind: packet.drive().kind(),
                    incident: read(&self.incident, &d),
                    absorbed: read_vec(&self.absorbed, &d),
                    reflected: read_vec(&self.reflected, &d),
                    incident_energy: l(0),
                    absorbed_energy: l(1),
                    reflected_energy: l(2),
                    work: l(3),
                    port: l(4),
                },
            },
            columns: ConditionalColumnImage {
                centers: self.centers.iter().map(|x| read_vec(x, &d)).collect(),
                radii: self.radii.iter().map(|x| read_vec(x, &d)).collect(),
            },
            peak_bits: read(&self.peak, &d)
                .to_integer()
                .to_u64()
                .ok_or(HnnError::CountOverflow)?,
        })
    }
}
