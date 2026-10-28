//! A live tower that receives, learns, releases and resumes from its own current.
//!
//! `pending` is the last arrived class. The stored current is immediately before that
//! class, so a subsequent observed class can compare the actual producing forward step
//! without replaying a prompt or doubling its last class. Generated classes advance the
//! same current but do not teach themselves as observations. The checkpoint includes the
//! current, optimizer, pending class, clocks and draw state; it contains no transcript.
use super::{LevelCredit, SectionReceipt, Tower, TowerFace, TowerLearner, TowerState};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::fmt::Write;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone)]
pub struct ContinuingTower {
    pub learner: TowerLearner,
    current: TowerState,
    pending: Option<usize>,
    random: u64,
    pub received: u64,
    pub released: u64,
}

impl ContinuingTower {
    pub fn new(learner: TowerLearner, seed: u64) -> Self {
        let current = learner.tower.rest();
        Self {
            learner,
            current,
            pending: None,
            random: seed,
            received: 0,
            released: 0,
        }
    }

    pub fn current(&self) -> &TowerState {
        &self.current
    }
    pub fn pending(&self) -> Option<usize> {
        self.pending
    }

    /// Receive a complete incoming chunk. A learned comparison spans the whole chunk,
    /// beginning at the actual carried current. Failure leaves the live body unchanged.
    pub fn receive(&mut self, arrived: &[usize], learn: bool) -> Result<Option<SectionReceipt>> {
        if arrived.is_empty() {
            return Ok(None);
        }
        if arrived
            .iter()
            .any(|&c| c >= self.learner.tower.declaration.alphabet)
        {
            return Err("incoming class outside the tower alphabet".into());
        }
        let received = self
            .received
            .checked_add(arrived.len() as u64)
            .ok_or("arrival count overflow")?;
        let mut classes = Vec::with_capacity(arrived.len() + 1);
        if let Some(p) = self.pending {
            classes.push(p);
        }
        classes.extend_from_slice(arrived);
        let mut state = self.current.clone();
        let receipt = if classes.len() > 1 && learn {
            let mut learner = self.learner.clone();
            let receipt = learner
                .section(std::slice::from_mut(&mut state), &[&classes])
                .map_err(|e| e.to_string())?;
            self.learner = learner;
            Some(receipt)
        } else {
            for &c in &classes[..classes.len() - 1] {
                advance_current(&self.learner.tower, &mut state, c)?;
            }
            None
        };
        self.current = state;
        self.pending = classes.last().copied();
        self.received = received;
        Ok(receipt)
    }

    /// Read the next face without consuming the pending arrival twice.
    pub fn face(&self) -> Result<TowerFace> {
        let c = self
            .pending
            .ok_or("receive a class before asking for a release")?;
        self.learner
            .tower
            .advance(&mut self.current.clone(), c)
            .map_err(|e| e.to_string())
    }

    /// Release on the current, keeping the returned modes for the next encounter.
    /// `agreement=1` samples the face; larger values sample its integer power.
    pub fn release(
        &mut self,
        count: usize,
        agreement: u32,
        stop: Option<usize>,
    ) -> Result<Vec<usize>> {
        if agreement == 0 {
            return Err("agreement must be positive".into());
        }
        let mut current = self.current.clone();
        let mut pending = self
            .pending
            .ok_or("receive a class before asking for a release")?;
        let mut random = self.random;
        let mut result = Vec::with_capacity(count);
        for _ in 0..count {
            let face = advance_current(&self.learner.tower, &mut current, pending)?;
            let masses: Vec<BigUint> = face
                .masses
                .iter()
                .map(|&m| BigUint::from(m).pow(agreement))
                .collect();
            let total: BigUint = masses.iter().sum();
            let mut draw = below(&mut random, &total)?;
            let mut selected = None;
            for (i, mass) in masses.iter().enumerate() {
                if draw < *mass {
                    selected = Some(i);
                    break;
                }
                draw -= mass;
            }
            pending = selected.ok_or("draw did not reach a class")?;
            result.push(pending);
            if stop == Some(pending) {
                break;
            }
        }
        let released = self
            .released
            .checked_add(result.len() as u64)
            .ok_or("release count overflow")?;
        self.current = current;
        self.pending = Some(pending);
        self.random = random;
        self.released = released;
        Ok(result)
    }

    /// Adopt newly learned material in the same native coordinates, retaining the live current.
    pub fn adopt(&mut self, learner: TowerLearner) -> Result<()> {
        let old = &self.learner.tower;
        let new = &learner.tower;
        if old.declaration != new.declaration || old.news != new.news {
            return Err(
                "new material has another declaration or clock; grow/rechart the current first"
                    .into(),
            );
        }
        if old.pair != new.pair
            || old.ring != new.ring
            || old.rotor != new.rotor
            || old.strands != new.strands
        {
            return Err("new material changes the current's attached coordinate charts".into());
        }
        self.learner = learner;
        Ok(())
    }

    /// Grow the current body while preserving its initial next-face behavior.
    pub fn grow(&mut self, factor: usize, seed: u64) -> Result<()> {
        let current = self
            .learner
            .tower
            .widen_current(&self.current, factor)
            .map_err(|e| e.to_string())?;
        let learner = self
            .learner
            .widened(factor, seed)
            .map_err(|e| e.to_string())?;
        self.current = current;
        self.learner = learner;
        Ok(())
    }

    pub fn to_text(&self) -> String {
        let pending = self.pending.map_or_else(|| "-".into(), |v| v.to_string());
        format!(
            "athena-continuing-v1\n{} {} {} {}\n--LEARNER--\n{}--CURRENT--\n{}",
            self.received,
            self.released,
            self.random,
            pending,
            self.learner.to_text(),
            state_text(&self.current)
        )
    }

    pub fn from_text(text: &str) -> Result<Self> {
        let (header, rest) = text
            .split_once("\n--LEARNER--\n")
            .ok_or("missing learner section")?;
        let (magic, counts) = header
            .split_once('\n')
            .ok_or("missing continuation header")?;
        if magic != "athena-continuing-v1" {
            return Err("unknown continuation format".into());
        }
        let fields: Vec<&str> = counts.split_whitespace().collect();
        if fields.len() != 4 {
            return Err("malformed continuation counters".into());
        }
        let (learner, current) = rest
            .split_once("--CURRENT--\n")
            .ok_or("missing current section")?;
        let learner = TowerLearner::from_text(learner).map_err(|e| e.to_string())?;
        let current = parse_state(current, &learner.tower)?;
        let pending = if fields[3] == "-" {
            None
        } else {
            Some(number(fields[3])?)
        };
        if pending.is_some_and(|p| p >= learner.tower.declaration.alphabet) {
            return Err("pending class outside alphabet".into());
        }
        Ok(Self {
            learner,
            current,
            pending,
            random: number(fields[2])?,
            received: number(fields[0])?,
            released: number(fields[1])?,
        })
    }
}

fn advance_current(tower: &Tower, state: &mut TowerState, class: usize) -> Result<TowerFace> {
    if state.credit.is_none() {
        return tower.advance(state, class).map_err(|e| e.to_string());
    }
    let opening = state.clone();
    let reaches = tower.reaches();
    let cell = tower
        .step(state, class, &reaches)
        .map_err(|e| e.to_string())?;
    let face = cell.face.clone();
    if let Some(credit) = state.credit.as_mut() {
        tower
            .advance_credit(credit, &opening, &[cell], &reaches)
            .map_err(|e| e.to_string())?;
    }
    Ok(face)
}

fn next(random: &mut u64) -> u64 {
    // SplitMix64 is the exterior draw source; its state is part of continuation.
    *random = random.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *random;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

fn below(random: &mut u64, total: &BigUint) -> Result<BigUint> {
    if total.is_zero() {
        return Err("empty receiving mass".into());
    }
    let bits = total.bits();
    let words = bits.div_ceil(64) as usize;
    let mask = (BigUint::one() << bits as usize) - BigUint::one();
    loop {
        let mut bytes = Vec::with_capacity(words * 8);
        for _ in 0..words {
            bytes.extend_from_slice(&next(random).to_le_bytes());
        }
        let draw = BigUint::from_bytes_le(&bytes) & &mask;
        if draw < *total {
            return Ok(draw);
        }
    }
}

fn pairs<T: std::fmt::Display>(out: &mut String, values: &[(T, T)]) {
    write!(out, "{}", values.len()).unwrap();
    for (re, im) in values {
        write!(out, " {re} {im}").unwrap();
    }
    out.push('\n');
}

fn state_text(s: &TowerState) -> String {
    let mut out = format!(
        "{} {} {} {} {}\n",
        s.previous,
        u8::from(s.reversed),
        s.news,
        s.modes.len(),
        u8::from(s.credit.is_some())
    );
    for level in &s.modes {
        pairs(&mut out, level);
    }
    pairs(&mut out, &s.ring);
    write!(out, "{}", s.hands.len()).unwrap();
    for &h in &s.hands {
        write!(out, " {}", u8::from(h)).unwrap();
    }
    out.push('\n');
    write!(out, "{}", s.strands.len()).unwrap();
    for c in &s.strands {
        write!(out, " {c}").unwrap();
    }
    out.push('\n');
    match &s.open {
        None => out.push_str("none\n"),
        Some(f) => {
            write!(out, "face {} {}", f.total, f.masses.len()).unwrap();
            for m in &f.masses {
                write!(out, " {m}").unwrap();
            }
            out.push('\n');
        }
    }
    if let Some(credit) = &s.credit {
        for c in credit {
            for v in [&c.push, &c.along, &c.around, &c.gate_bias, &c.gate] {
                pairs(&mut out, v);
            }
        }
    }
    out
}

fn number<T: std::str::FromStr>(text: &str) -> Result<T> {
    text.parse()
        .map_err(|_| "invalid numeric state field".into())
}
fn token<'a>(it: &mut std::str::SplitWhitespace<'a>) -> Result<&'a str> {
    it.next().ok_or_else(|| "truncated current".into())
}
fn take<T: std::str::FromStr>(it: &mut std::str::SplitWhitespace<'_>) -> Result<T> {
    number(token(it)?)
}
fn bit(it: &mut std::str::SplitWhitespace<'_>) -> Result<bool> {
    match token(it)? {
        "0" => Ok(false),
        "1" => Ok(true),
        _ => Err("invalid current bit".into()),
    }
}
fn read_pairs<T: std::str::FromStr>(
    it: &mut std::str::SplitWhitespace<'_>,
    count: usize,
) -> Result<Vec<(T, T)>> {
    let n: usize = take(it)?;
    if n != count {
        return Err("current extent does not match its tower".into());
    }
    (0..n).map(|_| Ok((take(it)?, take(it)?))).collect()
}
fn parse_state(text: &str, tower: &Tower) -> Result<TowerState> {
    let mut it = text.split_whitespace();
    let mut s = tower.rest();
    s.previous = take(&mut it)?;
    if s.previous > tower.declaration.alphabet {
        return Err("previous class outside alphabet".into());
    }
    s.reversed = bit(&mut it)?;
    s.news = take(&mut it)?;
    let levels: usize = take(&mut it)?;
    if levels != tower.declaration.levels {
        return Err("current has another level count".into());
    }
    let credit = bit(&mut it)?;
    for level in &mut s.modes {
        *level = read_pairs(&mut it, tower.declaration.modes)?;
    }
    s.ring = read_pairs(&mut it, s.ring.len())?;
    let hands: usize = take(&mut it)?;
    if hands != s.hands.len() {
        return Err("ring hands have another extent".into());
    }
    s.hands = (0..hands).map(|_| bit(&mut it)).collect::<Result<_>>()?;
    let strands: usize = take(&mut it)?;
    if strands != s.strands.len() {
        return Err("strand current has another extent".into());
    }
    s.strands = (0..strands).map(|_| take(&mut it)).collect::<Result<_>>()?;
    match token(&mut it)? {
        "none" => s.open = None,
        "face" => {
            let total: u128 = take(&mut it)?;
            let count: usize = take(&mut it)?;
            if count != tower.declaration.alphabet {
                return Err("open face has another alphabet".into());
            }
            let masses: Vec<u128> = (0..count).map(|_| take(&mut it)).collect::<Result<_>>()?;
            let sum = masses
                .iter()
                .try_fold(0u128, |a, &b| a.checked_add(b))
                .ok_or("open mass overflow")?;
            if total == 0 || sum != total {
                return Err("open face total differs from its masses".into());
            }
            s.open = Some(TowerFace { masses, total });
        }
        _ => return Err("invalid open receiving face".into()),
    }
    if credit {
        let template = tower
            .rest_with_credit()
            .credit
            .ok_or("missing credit shape")?;
        let mut all = Vec::with_capacity(levels);
        for c in template {
            all.push(LevelCredit {
                push: read_pairs(&mut it, c.push.len())?,
                along: read_pairs(&mut it, c.along.len())?,
                around: read_pairs(&mut it, c.around.len())?,
                gate_bias: read_pairs(&mut it, c.gate_bias.len())?,
                gate: read_pairs(&mut it, c.gate.len())?,
            });
        }
        s.credit = Some(all);
    }
    if it.next().is_some() {
        return Err("trailing current fields".into());
    }
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::tower::{ContactLaw, TowerDeclaration};
    fn body() -> ContinuingTower {
        let declaration = TowerDeclaration {
            alphabet: 4,
            width: 4,
            modes: 4,
            contacts: 8,
            levels: 2,
            gated: true,
            turned: false,
            pumped: false,
            contact: ContactLaw::Rectifying,
        };
        let keys: Vec<u8> = (0..65536).map(|i| (i * 73 + 19) as u8).collect();
        let tower = Tower::found(declaration, &keys).unwrap();
        ContinuingTower::new(TowerLearner::new(tower, 9), 42)
    }
    #[test]
    fn receiving_chunks_and_cold_resume_keep_the_same_future() {
        let mut whole = body();
        let mut chunks = whole.clone();
        whole.receive(&[0, 1, 2, 3, 1, 0, 2], false).unwrap();
        chunks.receive(&[0, 1, 2], false).unwrap();
        chunks = ContinuingTower::from_text(&chunks.to_text()).unwrap();
        chunks.receive(&[3, 1, 0, 2], false).unwrap();
        assert_eq!(whole.current, chunks.current);
        assert_eq!(whole.face().unwrap(), chunks.face().unwrap());
        assert_eq!(
            whole.release(24, 2, None).unwrap(),
            chunks.release(24, 2, None).unwrap()
        );
        assert_eq!(whole.to_text(), chunks.to_text());
    }
    #[test]
    fn learned_current_and_draw_resume_together() {
        let mut live = body();
        live.receive(&[0, 1, 0, 1, 0, 1, 0, 1, 0], true).unwrap();
        live.release(5, 1, None).unwrap();
        let mut resumed = ContinuingTower::from_text(&live.to_text()).unwrap();
        assert_eq!(
            live.receive(&[2, 3, 2, 3], true).unwrap(),
            resumed.receive(&[2, 3, 2, 3], true).unwrap()
        );
        assert_eq!(
            live.release(12, 1, None).unwrap(),
            resumed.release(12, 1, None).unwrap()
        );
        assert_eq!(live.to_text(), resumed.to_text());
    }
}
