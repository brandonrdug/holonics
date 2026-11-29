// A timing read of the level's host face at the line's sizes: periods 4093 and 4091, a level of width 64, 2,278 held units,
// a batch-read of JOBS compared epochs. A ruler: it changes no state.
use holonics_engine::field::unit_face::{face_batch_through, face_len, FaceOffsets, FaceUnits};
use holonics_engine::field::*;
use std::collections::HashMap;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn signed(&mut self, bits: u32) -> i32 {
        ((self.next() >> 20) as i64 % (1i64 << bits)) as i32 - (1i32 << (bits - 1))
    }
}

fn units(periods: [usize; 2], n: usize, rng: &mut Rng) -> FaceUnits {
    let mut residues: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
    let mut at: [HashMap<usize, usize>; 2] = [HashMap::new(), HashMap::new()];
    let mut unit = Vec::new();
    let mut index = HashMap::new();
    while unit.len() < n {
        let k = 2 + (rng.next() % 5) as usize;
        let w = (rng.next() % 244u64.pow(k as u32).max(1)) as u128;
        if index.contains_key(&(k, w)) {
            continue;
        }
        let mut slot = [0usize; 2];
        for i in 0..2 {
            let r = (w % periods[i] as u128) as usize;
            slot[i] = *at[i].entry(r).or_insert_with(|| {
                residues[i].push(r);
                residues[i].len() - 1
            });
        }
        index.insert((k, w), unit.len());
        unit.push(slot);
    }
    FaceUnits { periods, residues, unit, index }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let jobs_n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(370);
    let wbits: u32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(18);
    let reps: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(5);
    let d = Declaration { alphabet: 5, width: 8, heads: 2, modes: 3, still: 0, contacts: 4, ticks: 2, frames: 2, reach: 16, lanes: 1, depth: 0, carry: 0, triads: 0, opening: false, junction: false, mark: false, loud: false, crossing: false, closed: 0, pump: false, lane_leak: false, friction: false, friction_gate: false, fade: false, fade_rate: false, twin: false };
    let keys: Vec<u8> = (0..1u32 << (FACE_BITS - 1)).map(|i| i.wrapping_mul(2654435761).to_be_bytes()[0]).collect();
    let field = Constitution::found(d, &keys).unwrap();
    let periods = [4093usize, 4091];
    let d1 = 64usize;
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let fu = units(periods, 2278, &mut rng);
    let off = FaceOffsets::at(0, periods, d1);
    let mut glue = vec![0i32; face_len(periods, d1)];
    for g in glue.iter_mut() {
        *g = rng.signed(wbits);
    }
    let epochs = jobs_n + 8;
    let read: Vec<i32> = (0..epochs * d1).map(|_| rng.signed(18)).collect();
    let jobs: Vec<(usize, Option<usize>)> = (0..jobs_n).map(|j| (j, if rng.next() % 10 < 6 { Some((rng.next() % 2278) as usize) } else { None })).collect();
    println!("FACE_BENCH jobs={} held={} units={} residues={}+{} d1={} threads={} wbits={}", jobs.len(), jobs.iter().filter(|j| j.1.is_some()).count(), fu.unit.len(), fu.residues[0].len(), fu.residues[1].len(), d1, rayon::current_num_threads(), wbits);
    let mut sums = (0u128, 0u128);
    let mut check = 0i128;
    let mut code_all = 0i64;
    for _ in 0..reps {
        let mut g = vec![0i128; glue.len()];
        let t0 = Instant::now();
        let ((code, n, esc), backs) = face_batch_through(&field, &glue, &off, d1, &read, &jobs, &fu, Some(&mut g), true);
        let t1 = Instant::now();
        let t2 = t1;
        sums.0 += (t1 - t0).as_micros();
        sums.1 += (t2 - t1).as_micros();
        check = g.iter().enumerate().map(|(i, v)| v.wrapping_mul(i as i128 + 1)).fold(0i128, |a, b| a.wrapping_add(b)) + backs.iter().enumerate().map(|(i, &v)| v as i128 * (i as i128 + 1)).sum::<i128>();
        code_all = code + n as i64 + esc as i64;
    }
    let (b, k) = (sums.0 as f64 / reps as f64 / 1000.0, sums.1 as f64 / reps as f64 / 1000.0);
    println!("FACE_BENCH batch_ms={:.2} back_ms={:.2} total_ms={:.2} us_a_job={:.1} code={} check={}", b, k, b + k, (b + k) * 1000.0 / jobs.len() as f64, code_all, check);
}
