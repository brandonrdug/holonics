//! The check's CPU stream under the root-square step and the collision at several openings and leaks (the level-0 record, §47).
//! Run as an example of `holonics-hnn` (copy to crates/hnn/examples/ and `cargo run --release -p holonics-hnn --example opening_read`):
//! one stream, one walker, 16384 places of crates/hnn/src/level.rs, a section every 512 places, the structure fixed by command.
use holonics_hnn::level::{self, empty_history, push, Leak, Level, Navigator, Read};
fn main() {
    let places = 16384usize;
    let mut text = Vec::new();
    while text.len() < places {
        text.extend_from_slice(include_bytes!("../src/level.rs"));
    }
    text.truncate(places);
    let arms: Vec<(&str, bool, u32, u64)> = vec![("old", false, 12, 1), ("col o1 l12", true, 12, 1), ("col o4 l12", true, 12, 4), ("col o16 l12", true, 12, 16), ("col o64 l12", true, 12, 64), ("col o1 l9", true, 9, 1), ("col o16 l9", true, 9, 16), ("col o1 l6", true, 6, 1), ("col o16 l6", true, 6, 16)];
    for (name, fuse, lb, ok) in arms {
        let mut cpu = Level::new(20, true);
        cpu.propose();
        let quarter = (1 << holonics_hnn::word::FACE_BITS) / 4;
        cpu.add(level::COPY, true, 1 << 14);
        cpu.add(level::COPY | 0b111, true, 1 << 14);
        cpu.add(level::UNIT1 | 0b111, true, quarter);
        cpu.add(level::UNIT2 | level::OPEN, true, quarter);
        cpu.add(level::INTENT | 0b111, true, quarter);
        let nav = |t: u8, a: u8, back: bool| Navigator { t, a, back };
        cpu.add_with(level::NAV, nav(b'\n', b'\n', false), None, true, quarter);
        cpu.fuse = fuse;
        cpu.leak = Leak::with(lb);
        cpu.leak.open *= ok;
        let mut hist = empty_history();
        let sec = 512usize;
        let mut seg = Vec::new();
        let mut acc = 0i64;
        for (j, &u) in text.iter().enumerate() {
            if j % sec == 0 {
                cpu.open_section(sec as u64);
            }
            let c = cpu.place(&hist, u, Read { learn: true, measure: false, loo: false });
            acc += c;
            push(&mut hist, u, c);
            cpu.close(&mut hist, true);
            if (j + 1) % 2048 == 0 {
                seg.push(acc >> 16);
                acc = 0;
            }
        }
        println!("{name:12} bits by 2048: {:?} total {}", seg, seg.iter().sum::<i64>());
    }
}
