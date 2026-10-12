//! **D1, the exact cell codec over a matched port** (the
//! [bank record](../../../../research/records/2026-10-10_A_BANK_OF_RINGS_SOUNDS_ITS_EMISSION_ON_A_BOUNDED_LATTICE.md)
//! §18–§20; the [dynamics record](../../../../research/records/2026-10-10_DYNAMICS_EXECUTING_ENCODED_DYNAMICS_IS_THE_NATIVE_COMPOSITION_OF_THE_ACOUSTIC_STEP.md)).
//! Per tick: the next cell of the driven coordinate's phase point (3 bits: a quadrant class, or 4 at the origin),
//! optionally its octant bit, and the sample's index within the cell's PCM interval, the complete residual.
//! The independent decoder re-executes the ring's continuing state from the cells and indices and checks the
//! ring's inverse tick against every sample. Shared by the examples that run it, on the ring and lattice each
//! declares (one law, parameterized by its ring's operands, lattice and driven coordinate).
#![allow(dead_code)]

use holonics::hnn::constitution::Lattice;
use holonics::hnn::ring::ResonatorOperands;
use holonics::hnn::wave::{MatchedWave, WavePort};
use holonics::ratio::Rat;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// The PCM lattice `2^(−15)`: a 16-bit sample `s` is the amplitude `s 2^(−15)`.
pub const PCM: u32 = 15;

/// The interval of PCM integers a sample may take so that ring `operands`, at tick `n` from state
/// `[u, w]`, lands in `class` (`None`: the origin), widened by one value at each end for the
/// lattice's rounding (record §16, §18): the ring owner's `ResonatorOperands::drive_interval` at the
/// PCM grain `2^(−15)` over the 16-bit range. Shared by the encoder and the independent decoder.
pub fn cell_interval(
    operands: &ResonatorOperands,
    coordinate: usize,
    n: usize,
    u: &[Rat],
    w: &[Rat],
    class: Option<u8>,
    octant: Option<bool>,
) -> (BigInt, BigInt) {
    let grain = Rat::new(BigInt::one(), BigInt::one() << PCM as usize);
    operands
        .drive_interval(n, coordinate, [u, w], class, octant, &grain, (BigInt::from(-32768), BigInt::from(32767)))
        .unwrap()
}

/// Bits needed for an index into `count` values (`0` when one value).
pub fn index_width(count: &BigInt) -> u64 {
    if *count <= BigInt::one() { 0 } else { (count - 1u32).bits() }
}

pub fn push_bits(out: &mut Vec<bool>, value: u64, width: u64) {
    for k in (0..width).rev() {
        out.push((value >> k) & 1 == 1);
    }
}

pub fn read_bits(bits: &[bool], at: &mut usize, width: u64) -> u64 {
    let mut value = 0u64;
    for _ in 0..width {
        value = (value << 1) | u64::from(bits[*at]);
        *at += 1;
    }
    value
}

/// **The encoder** (record §18's consumer; §20's octant option): a header (ring 5 bits, sample rate 32 bits, ticks 32 bits, octant 1
/// bits) and per tick the next cell (3 bits: class 0–3, or 4 for the origin) and the sample's index
/// in that cell's interval, packed into bytes with the last byte zero-padded.
pub fn encode(
    operands: &ResonatorOperands,
    lattice: Lattice,
    coordinate: usize,
    b: usize,
    stream: &[Rat],
    rate: u32,
    fine: bool,
) -> Vec<u8> {
    use holonics::hnn::dynamic_section::quadrant;
    let operands = operands.clone();
    let mut port = WavePort::on_lattice(operands.clone(), coordinate, lattice).unwrap();
    let pcm = Rat::from_integer(BigInt::one() << PCM as usize);
    let mut bits = Vec::new();
    push_bits(&mut bits, b as u64, 5);
    push_bits(&mut bits, u64::from(rate), 32);
    push_bits(&mut bits, stream.len() as u64, 32);
    push_bits(&mut bits, u64::from(fine), 1);
    for (n, sample) in stream.iter().enumerate() {
        let [u, w] = port.state().map(<[Rat]>::to_vec);
        let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), vec![sample.clone()]).unwrap();
        let tick = port.receive(&wave).unwrap().next().unwrap().unwrap();
        let next = [tick.step.state[1][coordinate].clone(), tick.step.state[0][coordinate].clone()];
        let class = quadrant(&next);
        let octant = (fine && class.is_some()).then(|| next[0].abs() >= next[1].abs());
        let (lo, hi) = cell_interval(&operands, coordinate, n, &u, &w, class, octant);
        let v = (sample * &pcm).to_integer();
        assert!(lo <= v && v <= hi, "ring {b}: the sample lies in its cell's interval at tick {n}");
        push_bits(&mut bits, u64::from(class.unwrap_or(4)), 3);
        if let Some(wide) = octant {
            push_bits(&mut bits, u64::from(wide), 1);
        }
        push_bits(&mut bits, (&v - &lo).to_u64().unwrap(), index_width(&(&hi - &lo + 1)));
    }
    bits.chunks(8)
        .map(|byte| byte.iter().enumerate().fold(0u8, |acc, (k, bit)| acc | (u8::from(*bit) << (7 - k))))
        .collect()
}

/// **The independent decoder**: from the bytes alone and the declared ring of the header, starting at
/// the declared rest state, it reads each tick's cell and index, recovers the sample from the
/// interval its own state gives, forward-ticks to regenerate the state and carry, checks that the
/// state lands in the cell it read, and checks the ring's inverse tick against the sample. Returns
/// the rate and the samples as PCM integers.
pub fn decode(
    bytes: &[u8],
    operands_of: impl Fn(usize) -> Option<ResonatorOperands>,
    lattice: Lattice,
    coordinate: usize,
) -> Result<(u32, Vec<i16>), String> {
    use holonics::hnn::dynamic_section::quadrant;
    use holonics::hnn::ring::ResonatorRemainders;
    let bits: Vec<bool> = bytes.iter().flat_map(|byte| (0..8).map(move |k| (byte >> (7 - k)) & 1 == 1)).collect();
    let mut at = 0usize;
    let b = read_bits(&bits, &mut at, 5) as usize;
    let rate = read_bits(&bits, &mut at, 32) as u32;
    let ticks = read_bits(&bits, &mut at, 32) as usize;
    let fine = read_bits(&bits, &mut at, 1) == 1;
    let operands = operands_of(b).ok_or("a ring of the declared ladder")?;
    let mut port = WavePort::on_lattice(operands.clone(), coordinate, lattice).unwrap();
    let scale = Rat::new(BigInt::one(), BigInt::one() << PCM as usize);
    let mut out = Vec::with_capacity(ticks);
    let mut before = ResonatorRemainders::default();
    for n in 0..ticks {
        let [u, w] = port.state().map(<[Rat]>::to_vec);
        let code = read_bits(&bits, &mut at, 3) as u8;
        let class = (code < 4).then_some(code);
        let octant = (fine && class.is_some()).then(|| read_bits(&bits, &mut at, 1) == 1);
        let (lo, hi) = cell_interval(&operands, coordinate, n, &u, &w, class, octant);
        let index = read_bits(&bits, &mut at, index_width(&(&hi - &lo + 1)));
        let v = &lo + BigInt::from(index);
        let x = Rat::from_integer(v.clone()) * &scale;
        let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), vec![x.clone()]).unwrap();
        let tick = port.receive(&wave).unwrap().next().unwrap().map_err(|e| e.to_string())?;
        let next = [tick.step.state[1][coordinate].clone(), tick.step.state[0][coordinate].clone()];
        if quadrant(&next) != class || octant.is_some_and(|wide| (next[0].abs() >= next[1].abs()) != wide) {
            return Err(format!("tick {n}: the regenerated state leaves the cell read"));
        }
        let drive = operands
            .inverse_step(n, [&u, &w], [&tick.step.state[0], &tick.step.state[1]], &before, tick.step.remainders(), Some(&lattice))
            .map_err(|e| e.to_string())?;
        if drive.iter().enumerate().any(|(k, d)| *d != if k == coordinate { x.clone() } else { Rat::zero() }) {
            return Err(format!("tick {n}: the inverse tick does not return the sample"));
        }
        before = tick.step.remainders().clone();
        out.push(v.to_i16().ok_or("a 16-bit sample")?);
    }
    Ok((rate, out))
}

