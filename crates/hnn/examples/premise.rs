//! A ruler: the premise read's diet (research/records/receipts/2026-12-05_premise_level0/prep.py) read by this crate's level, in
//! the reader's order, printing the reader's tables, so the law can be set beside the premise read's own outputs.
//! `cargo run --release -p holonics-hnn --example premise -- DIR [room] [hand]`
#![allow(clippy::disallowed_methods, clippy::float_arithmetic, clippy::cast_precision_loss)]
use holonics_hnn::level::{describe, empty_history, push, Level, Read, LAP};
use std::time::Instant;

const PASSAGE: usize = 4096;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = &args[1];
    let room: u32 = args.get(2).map_or(24, |s| s.parse().unwrap());
    let hand = args.get(3).is_some_and(|s| s == "hand");
    let regs = ["prose", "lean", "rust"];
    let diet: Vec<Vec<u8>> = regs.iter().map(|r| std::fs::read(format!("{dir}/diet_{r}.bin")).unwrap()).collect();
    let held: Vec<Vec<u8>> = regs.iter().map(|r| std::fs::read(format!("{dir}/held_{r}.bin")).unwrap()).collect();
    let mut m = Level::new(room, !hand);
    if hand {
        m.contacts[0].w = [[(1 << 16) * 3 / 10; 8]; 3];
        for order in 1..=6u32 {
            let mask = (0..order * 3).fold(0u32, |a, b| a | 1 << b);
            m.add(mask, true, (1 << 16) * 3 / 10);
        }
    } else {
        m.propose();
    }
    let npass = diet.iter().map(|d| d.len() / PASSAGE).min().unwrap();
    let mut acc = [[0i64; 10]; 3];
    let mut cnt = [[0u64; 10]; 3];
    let t0 = Instant::now();
    let (mut in_lap, mut meas, mut loos, mut places) = (0usize, 0usize, 0usize, 0u64);
    for p in 0..npass {
        for reg in 0..3 {
            let mut hist = empty_history();
            for &u in &diet[reg][p * PASSAGE..(p + 1) * PASSAGE] {
                let read = Read { learn: true, measure: in_lap >= LAP / 2, loo: places & 3 == 0, deposit: true };
                let c = m.place(&hist, u, read);
                acc[reg][p * 10 / npass] += c;
                cnt[reg][p * 10 / npass] += 1;
                push(&mut hist, u, c);
                places += 1;
                in_lap += 1;
                meas += usize::from(read.measure);
                loos += usize::from(read.loo);
                if in_lap == LAP {
                    m.end_lap(meas, loos);
                    (in_lap, meas, loos) = (0, 0, 0);
                    if m.lap % 16 == 0 {
                        eprintln!("lap {} places {places} standing {} founded {} rested {} {:.0} s", m.lap, m.contacts.iter().filter(|c| c.standing).count(), m.founded, m.rested, t0.elapsed().as_secs_f64());
                    }
                }
            }
        }
    }
    let secs = t0.elapsed().as_secs_f64();
    println!("# room {room} hand {hand} places {places} wall {secs:.1} s, {:.0} places a second", places as f64 / secs);
    println!("## News at the face while reading the diet, bits an octet, by tenth");
    for reg in 0..3 {
        let row: Vec<String> = (0..10).map(|d| format!("{:.3}", acc[reg][d] as f64 / 65536.0 / cnt[reg][d].max(1) as f64)).collect();
        println!("{:5}  {}", regs[reg], row.join("  "));
    }
    m.contacts.retain(|c| c.standing);
    for (name, learn) in [("no deposit", false), ("read live", true)] {
        println!("## Unseen files, {name}, bits an octet");
        for reg in 0..3 {
            let (mut tot, mut n) = (0i64, 0u64);
            for pas in held[reg].chunks(PASSAGE) {
                let mut hist = empty_history();
                for &u in pas {
                    let c = m.place(&hist, u, Read { learn, measure: false, loo: false, deposit: true });
                    tot += c;
                    n += 1;
                    push(&mut hist, u, c);
                }
            }
            println!("{:5}  {:.3}", regs[reg], tot as f64 / 65536.0 / n as f64);
        }
    }
    println!("## Standing rings ({}), by their saving left out (bits a place)", m.contacts.len());
    let mut order: Vec<usize> = (0..m.contacts.len()).collect();
    order.sort_by_key(|&i| -m.contacts[i].rate);
    for &i in &order {
        let c = &m.contacts[i];
        let w7: f64 = (0..3).map(|k| f64::from(c.w[k][7])).sum::<f64>() / 3.0 / 65536.0;
        println!("{:<60} born {:3} saves {:.4} exponent at 33+ {:.2}", describe(c.mask), c.born, c.rate as f64 / 65536.0, w7);
    }
    println!("## Founding: {} founded, {} rested, {} laps", m.founded, m.rested, m.lap);
    for k in 0..3 {
        let (h, live) = m.sites[k].census();
        println!("ring {k}: {live} sites live of {} made, {} displaced; charged once {}, 2-3 {}, 4-15 {}, 16+ {}", m.sites[k].made, m.sites[k].displaced, h[0], h[1], h[2], h[3]);
    }
}
