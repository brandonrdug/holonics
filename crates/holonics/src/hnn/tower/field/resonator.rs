//! [definition; theory, November 9 18:05; built agent-inferred, November 9] **A turned band is a resonator at its port**
//! (Lean `HNN/Ring`, the ring's parametron of campaign 2, [`crate::hnn::ring`]). The tick field's faces accumulated
//! (`x ← x + O y + b_o`): nothing held a kept amount, and nothing balanced its power. Here each turned band (a turned head's
//! `n` complex modes at a site) keeps its amount in a storage `Q = diag(K, C)` on the pair `(u, w)` of each mode's
//! displacement and velocity, realified (the real part, the in-phase axis, then the imaginary, the quadrature). The current
//! `y` the contact gathers for that head and site is the wave `β` arriving at the band's port. Across the `K` ticks the band
//! turns at its own frequency by a Cayley tick, and its amount changes only through its dissipation `D`, its pump and its
//! port:
//!
//! ```text
//! pump       K_t = K − 2p R(0) = diag(K − 2p, K + 2p)           a standing pump on the shells' in-phase axis
//! solve      M ω = 2C w + h β − h K_t u,   M = 2C + (h/Y) + h D + (h²/2) K_t     (diagonal: one mode's side a row)
//! state      u′ = u + h ω,   w′ = 2ω − w
//! emission   s′ = β − (2/Y) ω                                     what the site passes on and the readout reads
//! balance    E′ − E = pump + port − dissipation + chart
//!            E = ½⟨w, C w⟩ + ½⟨u, K_t u⟩,  port = (hY/4)(|β|² − |s′|²) = ⟨ω, β⟩ − (h/Y)|ω|²,  dissipation = h⟨ω, D ω⟩
//!            chart = ⟨ω, M ω − r⟩,  |chart| ≤ ‖ω‖₁ ‖M‖∞ 2^(−16)                      the certified bound
//! ```
//!
//! [definition; agent-inferred, November 9] **The declared units.** The hop is the tick, `h = 1`, and the port's admittance
//! is the wave's reference, `Y = 1`: the current is read in the units its port admits, and `C`, `K`, `D` and `p` are read
//! against it. Both enter the law as the integers `2^25` (`h/Y` on the operator's `2^(−25)`) and the shift by one
//! (`2/Y`), not as picked widths. With `h = 1` the state's update is exact on the faces' grain: `u′ = u + ω` and
//! `w′ = 2ω − w` leave no split (ring.rs's `split` is zero).
//!
//! [definition; agent-inferred, November 9] **The executed solve carries its rate with its remainder** (ring.rs's lattice
//! carry, `hnn::chart::carry`): `M` is diagonal (`K`, `C`, `D` scalars a mode, the standing pump's reflection diagonal on the
//! in-phase axis `a = 1`), so each side's rate is `ω = 2 r / M` on `2^(−16)` (`r` on `2^(−40)`, `M` on `2^(−25)`), split at
//! the nearest point of the faces' grain, ties upward, its remainder carried to the next tick in units of `1/M` of the grain
//! (`|rem| ≤ M/2`): error feedback, so `|ω − M⁻¹r| < 2^(−16)` and the chart term is within `‖ω‖₁ ‖M‖∞ 2^(−16)`
//! (`ResonatorStep::bound` with the exact inverse, `δ = 0`). The tick closes exactly (an algebraic identity of the update,
//! checked on every tick), and the chart term within its bound; a tick that does not is refused, on the host and the card
//! alike. A band's state opens at rest (`u = w = 0`, no remainder) at every region's first tick: the stored amount belongs to
//! the region's passage, and only the constitution persists, through deposition.
//!
//! [definition; agent-inferred, November 9] **The material and its certificate.** `C`, `K`, `D` and `p` are four families
//! of `H_turned · n` entries on `2^(−24)` (a band and mode each), learned through the deposition by the adjoint of the tick
//! below. The certificate is ring.rs's (`ResonatorMaterial::certify`): `C ⪰ 0`, `D ⪰ 0`, `p ≥ 0` and the signed form
//! `2C + hD + (h²/2) K_t ⪰ 0`, here `2C + D + K/2 − p ≥ 0` a mode; it bounds `M` below by the port, `M ⪰ h/Y`. A material
//! outside it is refused by the forward; a deposit's step that would leave it is held on that mode ([`certified_step`]).
//! Founded (and opened beside a state written before the join) at `C = ½`, `K = 2`, `D = 0`, `p = 0`: lossless and
//! unpumped, its closed tick the quarter turn (the Cayley multiplier `(2 + 2i)/(2 − 2i) = i`, the rational turn of finite
//! order; `K/C = 4`), and its storage admittance `2C/h` the port's `1/Y`.
//!
//! [definition; agent-inferred, November 9] **The return** (ring.rs's `ResonatorOperands::reverse`, the paired adjoint read
//! at the tick's own producing state): with covectors `ū′`, `w̄′` on the next state and `s̄′` on the emission,
//!
//! ```text
//! z̄ = h ū′ + 2 w̄′ − (2/Y) s̄′,   r̄ = M⁻ᵀ z̄,   β̄ = s̄′ + h r̄,   ū = ū′ − h K_t r̄,   w̄ = −w̄′ + 2 C r̄
//! δC = ⟨r̄, 2(w − ω)⟩,  δK = −⟨r̄, u + hω/2⟩,  δD = −h⟨r̄, ω⟩,  δp = h⟨r̄, R(2u + hω)⟩,  R = diag(1, −1)
//! ```
//!
//! the executed solve's rounding not differentiated (ring.rs: "a rounding is not differentiated as a smooth map").
//!
//! [proved-derived; Lean `HNN/Ring.{ring_tick_executed_energy_balance, loaded_solve_chart_bound, ring_tick_conserves_mode_energy}`]
//! The balance and its bound are ring.rs's, read at a diagonal operator; the tests read the band's tick against
//! `ResonatorOperands::step` on the lattice `2^(−16)` bit for bit. Owed to #410: the face law `x = x⁰ + O s′ + b_o` read as
//! the interconnection of the site's standing part with its bands' emissions (a statement of the join itself, not of the
//! tick).

use super::*;

/// [definition; agent-inferred, November 9] **The balance's grain**, `2^(−57)`: a stored amount `½ C w²` is `C` on
/// `2^(−24)` times a velocity squared on `2^(−32)`, halved; the port's `⟨ω, β⟩` (on `2^(−32)`) and the chart's
/// `⟨ω, Mω − r⟩` (`2^(−16)` times `2^(−41)`) are exact there.
pub const BALANCE_BITS: u32 = 2 * FACE_BITS + MATERIAL_BITS + 1;

/// The port's term `h/Y` on the material's grain: the hop and the reference admittance, both one.
pub const PORT: i64 = 1 << MATERIAL_BITS;

/// The founded capacity `C = ½`, stiffness `K = 2`, dissipation and pump zero, on `2^(−24)`.
pub const FOUNDED: [i32; 4] = [1 << (MATERIAL_BITS - 1), 2 << MATERIAL_BITS, 0, 0];

/// An uncertified material, refused.
const UNCERTIFIED: &str = "a resonator's material outside its certificate (C, D, p ≥ 0 and 2C + D + K/2 − p ≥ 0)";
/// A tick that does not close within its bound, refused.
const UNCLOSED: &str = "a resonator tick that does not close within its certified bound";
const CARRIER: &str = "a resonator's term past its 128-bit carrier";

/// [definition] **One mode's material** on `2^(−24)`: capacity, stiffness, dissipation and the standing pump's strength.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ModeMaterial {
    pub c: i64,
    pub k: i64,
    pub d: i64,
    pub p: i64,
}

impl ModeMaterial {
    /// `K_t` on one side on `2^(−24)`: the in-phase axis (side 0, the real part) `K − 2p`, the quadrature (side 1) `K + 2p`.
    pub fn stiffness(&self, side: usize) -> i128 {
        let p2 = 2 * self.p as i128;
        self.k as i128 + if side == 0 { -p2 } else { p2 }
    }

    /// `M = 2C + h/Y + hD + (h²/2) K_t` on one side on `2^(−25)`, `z` the port's `h/Y` on `2^(−24)` (zero for a closed tick).
    pub fn operator(&self, side: usize, z: i64) -> i128 {
        4 * self.c as i128 + 2 * z as i128 + 2 * self.d as i128 + self.stiffness(side)
    }

    /// The certificate: `C, D, p ≥ 0` and `2C + D + K/2 − p ≥ 0` (on `2^(−25)`: `4c + 2d + k − 2p ≥ 0`).
    pub fn certified(&self) -> bool {
        self.c >= 0 && self.d >= 0 && self.p >= 0 && 4 * self.c as i128 + 2 * self.d as i128 + self.k as i128 - 2 * self.p as i128 >= 0
    }
}

/// [definition] **A band's energy balance** on `2^(−57)` ([`BALANCE_BITS`]), summed over the ticks and sites it is read on:
/// the stored amount before and after, the pump's, port's and dissipation's work, the executed solve's chart term and its
/// certified bound, and the band-ticks summed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BandBalance {
    pub before: i128,
    pub after: i128,
    pub pump: i128,
    pub port: i128,
    pub dissipation: i128,
    pub chart: i128,
    pub bound: i128,
    pub ticks: u64,
}

impl BandBalance {
    /// Another balance added, refused past the carrier.
    pub fn add(&mut self, o: &BandBalance) -> Result<()> {
        let sum = |a: i128, b: i128| a.checked_add(b).ok_or(TowerError::Refused(CARRIER));
        self.before = sum(self.before, o.before)?;
        self.after = sum(self.after, o.after)?;
        self.pump = sum(self.pump, o.pump)?;
        self.port = sum(self.port, o.port)?;
        self.dissipation = sum(self.dissipation, o.dissipation)?;
        self.chart = sum(self.chart, o.chart)?;
        self.bound = sum(self.bound, o.bound)?;
        self.ticks += o.ticks;
        Ok(())
    }

    /// **It closes**: `after − before = pump + port − dissipation + chart`, and `|chart| ≤ bound` (summed bounds bound the
    /// summed chart terms).
    pub fn closes(&self) -> bool {
        self.after - self.before == self.pump + self.port - self.dissipation + self.chart && self.chart.abs() <= self.bound
    }

    /// The work the ports, pumps and dissipation did, `pump + port − dissipation`.
    pub fn work(&self) -> i128 {
        self.pump + self.port - self.dissipation
    }
}

/// [definition] **One side of one mode's executed tick** (module doc), every term exact on its grain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SideTick {
    /// The next state and the carried remainder (in units of `1/M` of `2^(−16)`).
    pub u: i64,
    pub w: i64,
    pub rem: i64,
    /// The executed rate and the emission, on `2^(−16)`.
    pub rate: i64,
    pub emit: i64,
    /// `M` on `2^(−25)`.
    pub operator: i128,
    /// On `2^(−57)`: the stored amount before and after, the port's work, the dissipation and the chart term.
    pub before: i128,
    pub after: i128,
    pub port: i128,
    pub dissipation: i128,
    pub chart: i128,
}

/// A product refused where its factors' bits pass `126` (the card's check alike: its carrier is read from the factors, not
/// the product, so the host and the card refuse at the same operands).
fn mul(a: i128, b: i128) -> Result<i128> {
    let bits = |v: i128| 128 - v.unsigned_abs().leading_zeros();
    if a != 0 && b != 0 && bits(a) + bits(b) > 126 {
        return refuse(CARRIER);
    }
    Ok(a * b)
}

fn add(a: i128, b: i128) -> Result<i128> {
    a.checked_add(b).ok_or(TowerError::Refused(CARRIER))
}

/// [definition; agent-inferred, November 9] **One side's tick** at the port `z = h/Y` (`PORT` in the field; zero for a closed
/// tick, whose drive is then zero too): the solve, the carried rate, the state and the emission, and the balance's terms.
pub fn side_tick(mat: &ModeMaterial, side: usize, z: i64, beta: i64, u: i64, w: i64, rem: i64) -> Result<SideTick> {
    let (c, kt, d) = (mat.c as i128, mat.stiffness(side), mat.d as i128);
    let (b, u0, w0) = (beta as i128, u as i128, w as i128);
    let m = mat.operator(side, z);
    if m <= 0 {
        return refuse(UNCERTIFIED);
    }
    // r = 2C w + h β − h K_t u on 2^(−40).
    let r = add(add(mul(2 * c, w0)?, b << MATERIAL_BITS)?, -mul(kt, u0)?)?;
    // ω = 2r/M on 2^(−16), with the carried remainder, split at the nearest point, ties upward.
    let total = add(mul(2, r)?, rem as i128)?;
    let rate = add(mul(2, total)?, m)?.div_euclid(2 * m);
    let rem_next = total - rate * m;
    let rate = fit64(rate)?;
    let o = rate as i128;
    let u1 = fit64(u0 + o)?;
    let w1 = fit64(2 * o - w0)?;
    let zo = release(mul(z as i128, o)?, MATERIAL_BITS);
    let emit = fit64(b - 2 * zo)?;
    let energy = |u: i128, w: i128| -> Result<i128> { add(mul(c, mul(w, w)?)?, mul(kt, mul(u, u)?)?) };
    let oo = mul(o, o)?;
    Ok(SideTick {
        u: u1,
        w: w1,
        rem: fit64(rem_next)?,
        rate,
        emit,
        operator: m,
        before: energy(u0, w0)?,
        after: energy(u1 as i128, w1 as i128)?,
        port: add(mul(o, b)? << (MATERIAL_BITS + 1), -mul(2 * z as i128, oo)?)?,
        dissipation: mul(2 * d, oo)?,
        chart: mul(o, add(mul(m, o)?, -mul(2, r)?)?)?,
    })
}

/// [definition] **One side's return** at its producing state (module doc): from `s̄′`, `ū′`, `w̄′` on the covectors' grain,
/// `β̄`, `ū`, `w̄` and the four material covectors `[δC, δK, δD, δp]` on `2^(−40)` a real unit.
#[allow(clippy::too_many_arguments)]
pub fn side_return(mat: &ModeMaterial, side: usize, z: i64, u: i64, w: i64, rate: i64, ds: i64, du: i64, dw: i64) -> Result<(i64, i64, i64, [i128; 4])> {
    let m = mat.operator(side, z);
    // z̄ = ū′ + 2w̄′ − 2(h/Y) s̄′; with h/Y = 1 the last is 2 s̄′.
    let port_back = release(mul(2 * z as i128, ds as i128)?, MATERIAL_BITS);
    let zbar = add(add(du as i128, 2 * dw as i128)?, -port_back)?;
    // r̄ = z̄ / M on the covectors' grain (M on 2^(−25)).
    let rbar = div_nearest(mul(zbar, 1 << (MATERIAL_BITS + 1))?, m);
    let dbeta = fit64(ds as i128 + rbar)?;
    let du0 = fit64(du as i128 - release(mul(mat.stiffness(side), rbar)?, MATERIAL_BITS))?;
    let dw0 = fit64(-(dw as i128) + release(mul(2 * mat.c as i128, rbar)?, MATERIAL_BITS))?;
    let (u, w, o) = (u as i128, w as i128, rate as i128);
    let twice = add(2 * u, o)?;
    let sign = if side == 0 { 1 } else { -1 };
    let g = [mul(2 * rbar, w - o)?, -release(mul(rbar, twice)?, 1), -mul(rbar, o)?, sign * mul(rbar, twice)?];
    Ok((dbeta, du0, dw0, g))
}

/// The band's coordinates `[t][2M]` of head `h`'s mode `l`: the real part (the in-phase side) and the imaginary.
pub fn sides(d: &FieldDeclaration, h: usize, l: usize) -> [usize; 2] {
    let c = h * d.modes + l;
    [c, d.complex() + c]
}

impl FieldDeclaration {
    /// The resonator material's entries: one a turned band and mode, `H_turned · n` a family.
    pub fn resonator_len(&self) -> usize {
        if self.energy {
            0
        } else {
            self.paced_heads() * self.modes
        }
    }
}

impl Field {
    /// Turned head `h`'s mode `l`'s material.
    pub fn mode_material(&self, h: usize, l: usize) -> ModeMaterial {
        let (d, lay) = (&self.declaration, &self.layout);
        let at = d.moment_index(h) + l;
        let read = |start: usize| self.theta[start + at] as i64;
        ModeMaterial { c: read(lay.res_c), k: read(lay.res_k), d: read(lay.res_d), p: read(lay.res_p) }
    }

    /// Every turned band's material, `[band][mode]` flat, refused outside its certificate.
    pub(super) fn resonator_materials(&self) -> Result<Vec<ModeMaterial>> {
        let d = &self.declaration;
        let mut out = Vec::with_capacity(d.resonator_len());
        for h in (0..d.heads).filter(|&h| d.carries_moment(h)) {
            for l in 0..d.modes {
                let mat = self.mode_material(h, l);
                if !mat.certified() {
                    return refuse(UNCERTIFIED);
                }
                out.push(mat);
            }
        }
        Ok(out)
    }

    /// [definition; agent-inferred, November 9] **The bands' tick over a region** (module doc): each site's current `y`
    /// (`[t][2M]`, the wave arriving at every band) drives its turned bands from their state `(u, w)` and remainder, which
    /// step in place; the emission `[t][2M]` is returned, a still head's band passing its current through as it arrived (a
    /// still head is no resonator: no turn, no storage, its port lossless, `s′ = β`). Each turned band's balance at each
    /// site is checked to close within its bound and added into `balance` (`[band]`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn bands_tick(&self, mats: &[ModeMaterial], y: &[i64], u: &mut [i64], w: &mut [i64], rem: &mut [i64], rate: &mut [i64], balance: &mut [BandBalance]) -> Result<Vec<i64>> {
        let d = &self.declaration;
        let (n, m2) = (d.modes, 2 * d.complex());
        let sites = y.len() / m2;
        let mut emit = y.to_vec();
        for t in 0..sites {
            for (band, h) in (0..d.heads).filter(|&h| d.carries_moment(h)).enumerate() {
                let mut tick = BandBalance { ticks: 1, ..BandBalance::default() };
                let (mut norm, mut top) = (0i128, 0i128);
                for l in 0..n {
                    let mat = &mats[band * n + l];
                    for (side, c) in sides(d, h, l).into_iter().enumerate() {
                        let at = t * m2 + c;
                        let s = side_tick(mat, side, PORT, y[at], u[at], w[at], rem[at])?;
                        (u[at], w[at], rem[at], rate[at], emit[at]) = (s.u, s.w, s.rem, s.rate, s.emit);
                        tick.before = add(tick.before, s.before)?;
                        tick.after = add(tick.after, s.after)?;
                        tick.port = add(tick.port, s.port)?;
                        tick.dissipation = add(tick.dissipation, s.dissipation)?;
                        tick.chart = add(tick.chart, s.chart)?;
                        norm += (s.rate as i128).abs();
                        top = top.max(s.operator);
                    }
                }
                // |⟨ω, Mω − r⟩| ≤ ‖ω‖₁ ‖M‖∞ 2^(−16) on 2^(−57): ω on 2^(−16), M on 2^(−25).
                tick.bound = mul(norm, top)?;
                if !tick.closes() {
                    return refuse(UNCLOSED);
                }
                balance[band].add(&tick)?;
            }
        }
        Ok(emit)
    }

    /// [definition] **The bands' return over a region** at one tick (module doc): `ds` the emission's covector `[t][2M]`,
    /// returned in place as the current's (a still head's unchanged), `du`, `dw` the next state's covectors, returned in
    /// place as the producing state's, and the material covectors added into `g`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn bands_return(&self, mats: &[ModeMaterial], u: &[i64], w: &[i64], rate: &[i64], ds: &mut [i64], du: &mut [i64], dw: &mut [i64], g: &mut [i128]) -> Result<()> {
        let (d, lay) = (&self.declaration, &self.layout);
        let (n, m2) = (d.modes, 2 * d.complex());
        let sites = ds.len() / m2;
        for t in 0..sites {
            for (band, h) in (0..d.heads).filter(|&h| d.carries_moment(h)).enumerate() {
                for l in 0..n {
                    let mat = &mats[band * n + l];
                    for (side, c) in sides(d, h, l).into_iter().enumerate() {
                        let at = t * m2 + c;
                        let (db, du0, dw0, gm) = side_return(mat, side, PORT, u[at], w[at], rate[at], ds[at], du[at], dw[at])?;
                        (ds[at], du[at], dw[at]) = (db, du0, dw0);
                        for (start, v) in [lay.res_c, lay.res_k, lay.res_d, lay.res_p].into_iter().zip(gm) {
                            g[start + band * n + l] += v;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// [definition; agent-inferred, November 9] **A deposit's step held where it would leave the certificate** (ring.rs: a
/// candidate outside it is refused before publication). The step fluxes (`FieldLearner::deposit`), so it is not reread; at
/// each turned band's mode whose stepped material would leave the certificate, a capacity, dissipation or pump that would
/// fall below zero is carried halfway toward zero from where it stood (`⌊q/2⌋`, Lean `HNN/Ring.gain_backtrack_midpoint`'s
/// midpoint on the material's grain), and where the signed form still fails, the mode's pump and then its four entries are
/// held where they stood. Returns the modes held.
pub(super) fn certified_step(field: &Field, candidate: &mut Field) -> usize {
    let d = field.declaration;
    if d.energy {
        return 0;
    }
    let lay = field.layout.clone();
    let mut held = 0usize;
    for at in 0..d.resonator_len() {
        let read = |f: &Field| ModeMaterial { c: f.theta[lay.res_c + at] as i64, k: f.theta[lay.res_k + at] as i64, d: f.theta[lay.res_d + at] as i64, p: f.theta[lay.res_p + at] as i64 };
        if read(candidate).certified() {
            continue;
        }
        held += 1;
        for start in [lay.res_c, lay.res_d, lay.res_p] {
            if candidate.theta[start + at] < 0 {
                candidate.theta[start + at] = field.theta[start + at].div_euclid(2);
            }
        }
        if !read(candidate).certified() {
            candidate.theta[lay.res_p + at] = field.theta[lay.res_p + at];
        }
        if !read(candidate).certified() {
            for start in [lay.res_c, lay.res_k, lay.res_d, lay.res_p] {
                candidate.theta[start + at] = field.theta[start + at];
            }
        }
    }
    held
}

/// The resonator families at their founding ([`FOUNDED`]) over `len` entries each.
pub(super) fn found(layout: &FieldLayout, len: usize, theta: &mut [i32]) {
    for (start, v) in [layout.res_c, layout.res_k, layout.res_d, layout.res_p].into_iter().zip(FOUNDED) {
        theta[start..start + len].fill(v);
    }
}
