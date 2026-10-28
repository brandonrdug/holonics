//! Widen a learned plain tower by a function-preserving duplication.
//!
//! Repeated input coordinates are consumed by coefficient parts whose sum is the
//! old coefficient. Rows and biases are repeated. Thus every initial forward sum,
//! ratio, recurrence and emitted face is the old one. Zero-sum differences between
//! coefficient parts give the copied modes different learning returns, allowing
//! them to specialize on subsequent observations. No learned material is reset.
use super::{Layout, Tower, TowerError, TowerLearner, TowerState};

type Result<T> = std::result::Result<T, TowerError>;

fn random(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_add(0x9e3779b97f4a7c15);
    let mut x = *seed;
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}
fn vector(old: &[i32], new: &mut [i32], copies: usize) {
    for copy in 0..copies {
        new[copy * old.len()..(copy + 1) * old.len()].copy_from_slice(old);
    }
}
fn matrix(
    old: &[i32],
    new: &mut [i32],
    rows: usize,
    cols: usize,
    row_copies: usize,
    col_copies: usize,
    seed: &mut u64,
) -> Result<()> {
    let radius = old
        .iter()
        .map(|v| v.unsigned_abs() as i64)
        .max()
        .unwrap_or(0)
        / 16;
    let stride = cols * col_copies;
    for block in 0..row_copies {
        for row in 0..rows {
            for col in 0..cols {
                let value = old[row * cols + col] as i64;
                let base = value / col_copies as i64;
                let mut sum = 0i64;
                for part in 0..col_copies {
                    let v = if part + 1 == col_copies {
                        value - sum
                    } else {
                        let perturb = if radius == 0 {
                            0
                        } else {
                            (random(seed) % (2 * radius + 1) as u64) as i64 - radius
                        };
                        base + perturb
                    };
                    new[(block * rows + row) * stride + part * cols + col] = i32::try_from(v)
                        .map_err(|_| {
                            TowerError::Refused("a grown coefficient outgrew its carrier")
                        })?;
                    sum += v;
                }
            }
        }
    }
    Ok(())
}
impl Tower {
    /// Double or otherwise multiply width, modes and contacts without changing the
    /// current plain/gated forward function. Coupled ring/rotor/strand and keyed-turn
    /// charts require their own lifted maps and are not silently dropped here.
    pub fn widened(&self, factor: usize, mut seed: u64) -> Result<Self> {
        if factor < 2 {
            return Err(TowerError::Refused("growth needs at least two copies"));
        }
        if self.pair.is_some()
            || self.ring.is_some()
            || self.rotor.is_some()
            || self.strands.is_some()
            || self.declaration.turned
            || self.declaration.pumped
        {
            return Err(TowerError::Refused(
                "this growth map carries the plain/gated tower only",
            ));
        }
        let old = self.declaration;
        let mut d = old;
        d.width = d
            .width
            .checked_mul(factor)
            .ok_or(TowerError::Refused("grown width overflow"))?;
        d.modes = d
            .modes
            .checked_mul(factor)
            .ok_or(TowerError::Refused("grown modes overflow"))?;
        d.contacts = d
            .contacts
            .checked_mul(factor)
            .ok_or(TowerError::Refused("grown contacts overflow"))?;
        let mut grown = self.clone();
        grown.declaration = d;
        grown.layout = Layout::new(&d, 0, 0, 0, 0);
        grown.theta = vec![0; grown.layout.len];
        let (w, n, f, a) = (old.width, old.modes, old.contacts, old.alphabet);
        // Encoding emits repeated coordinates; it does not split them.
        for class in 0..a {
            vector(
                &self.theta
                    [self.layout.encoding + class * w..self.layout.encoding + (class + 1) * w],
                &mut grown.theta[grown.layout.encoding + class * d.width
                    ..grown.layout.encoding + (class + 1) * d.width],
                factor,
            );
        }
        for (ol, nl) in self.layout.levels.iter().zip(&grown.layout.levels) {
            for (from, to, len) in [
                (ol.move_re, nl.move_re, n),
                (ol.move_im, nl.move_im, n),
                (ol.contact_bias, nl.contact_bias, f),
                (ol.ret_bias, nl.ret_bias, w),
            ] {
                vector(
                    &self.theta[from..from + len],
                    &mut grown.theta[to..to + len * factor],
                    factor,
                );
            }
            for (from, to, rows, cols) in [
                (ol.push_re, nl.push_re, n, w),
                (ol.push_im, nl.push_im, n, w),
                (ol.read_re, nl.read_re, w, n),
                (ol.read_im, nl.read_im, w, n),
                (ol.contact, nl.contact, f, w),
                (ol.ret, nl.ret, w, f),
            ] {
                matrix(
                    &self.theta[from..from + rows * cols],
                    &mut grown.theta[to..to + rows * cols * factor * factor],
                    rows,
                    cols,
                    factor,
                    factor,
                    &mut seed,
                )?;
            }
            if old.gated {
                matrix(
                    &self.theta[ol.gate..ol.gate + n * w],
                    &mut grown.theta[nl.gate..nl.gate + n * w * factor * factor],
                    n,
                    w,
                    factor,
                    factor,
                    &mut seed,
                )?;
                vector(
                    &self.theta[ol.gate_bias..ol.gate_bias + n],
                    &mut grown.theta[nl.gate_bias..nl.gate_bias + n * factor],
                    factor,
                );
            }
            if old.contact != super::ContactLaw::Rectifying {
                matrix(
                    &self.theta[ol.pair..ol.pair + f * w],
                    &mut grown.theta[nl.pair..nl.pair + f * w * factor * factor],
                    f,
                    w,
                    factor,
                    factor,
                    &mut seed,
                )?;
                vector(
                    &self.theta[ol.pair_bias..ol.pair_bias + f],
                    &mut grown.theta[nl.pair_bias..nl.pair_bias + f * factor],
                    factor,
                );
            }
        }
        matrix(
            &self.theta[self.layout.readout..self.layout.readout + a * w],
            &mut grown.theta[grown.layout.readout..grown.layout.readout + a * d.width],
            a,
            w,
            1,
            factor,
            &mut seed,
        )?;
        grown.theta[grown.layout.readout_bias..grown.layout.readout_bias + a]
            .copy_from_slice(&self.theta[self.layout.readout_bias..self.layout.readout_bias + a]);
        Ok(grown)
    }

    pub fn widen_current(&self, current: &TowerState, factor: usize) -> Result<TowerState> {
        if current.credit.is_some() {
            return Err(TowerError::Refused(
                "growth of a carried credit needs its parameter lift",
            ));
        }
        if current.modes.len() != self.declaration.levels
            || current
                .modes
                .iter()
                .any(|v| v.len() != self.declaration.modes)
        {
            return Err(TowerError::Refused(
                "current does not belong to the source tower",
            ));
        }
        let mut state = current.clone();
        for v in &mut state.modes {
            let old = v.clone();
            v.clear();
            for _ in 0..factor {
                v.extend_from_slice(&old);
            }
        }
        Ok(state)
    }
}
impl TowerLearner {
    /// The material grows by the exact forward map. Optimizer coordinates are
    /// newly founded: the old moments are not passed off as derivatives in a new basis.
    pub fn widened(&self, factor: usize, seed: u64) -> Result<Self> {
        Ok(Self::new(self.tower.widened(factor, seed)?, self.rate_bits))
    }
}
