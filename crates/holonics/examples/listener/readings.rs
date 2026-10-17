//! Exterior readings of retained operands and the published contact placement.
//! No reading is consumed by a law, receiver, deposit or release.
use super::*;
use holonics::hnn::contact;
use holonics::hnn::reference::{Resident, WallTimes};

type PairKey = (usize, usize, usize);
type PairValues = (Vec<Rat>, Vec<Rat>);

/// The previous exterior pair reading, solely for changed-entry counts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Snapshot {
    pairs: BTreeMap<PairKey, PairValues>,
}

/// Read bits, pair families and contact placement, without mutating the machine.
pub fn lines(
    resident: &Resident,
    field: &Field,
    section: &str,
    previous: Option<&Snapshot>,
) -> Result<(Snapshot, Vec<String>)> {
    let material = resident.constitution();
    let mut lines = vec![format!(
        "observed_bits section={section} commit={} state_bits={} constitution_bits={}",
        material.commit(),
        resident.state_bits(),
        material.exact_bits()
    )];
    for (locus, bits) in material.carrier_bits_by_locus() {
        let exponent = match material.lattice(locus) {
            Ok(lattice) => lattice.exponent().to_string(),
            Err(HnnError::Lattice { .. }) => "declared".to_owned(),
            Err(error) => return Err(error.into()),
        };
        lines.push(format!("observed_locus section={section} locus={locus:?} exponent={exponent} entries={} remainders={} solved={}", bits.entries, bits.remainders, bits.solved));
    }
    let carried = material.carried_remainders();
    let mut snapshot = Snapshot::default();
    for &ring in field.sources() {
        for &offset in field.offsets() {
            let Some(port) = material.pair_port(ring, offset) else {
                lines.push(format!(
                    "observed_pair section={section} ring={ring} offset={offset} present=false"
                ));
                continue;
            };
            for (family, (name, rows)) in [
                ("e", port.outputs()),
                ("a", port.current_reads()),
                ("b", port.earlier_reads()),
            ]
            .into_iter()
            .enumerate()
            {
                let published: Vec<Rat> = rows.iter().flatten().cloned().collect();
                let mut remainder = vec![Rat::zero(); published.len()];
                for (locus, carrier, entry, value) in &carried {
                    if *locus == Locus::SourcePort(ring)
                        && *carrier == (Carrier::Pair { offset, family })
                    {
                        let slot = remainder
                            .get_mut(*entry)
                            .ok_or("pair remainder entry outside its family")?;
                        *slot = value.clone();
                    }
                }
                let retained: Vec<Rat> = published
                    .iter()
                    .zip(&remainder)
                    .map(|(p, r)| p + r)
                    .collect();
                let key = (ring, offset, family);
                let mut line = format!(
                    "observed_pair section={section} ring={ring} offset={offset} family={name} entries={} published_nonzero={} carried_nonzero={}",
                    published.len(),
                    published.iter().filter(|x| !x.is_zero()).count(),
                    remainder.iter().filter(|x| !x.is_zero()).count()
                );
                if let Some((old_published, old_retained)) =
                    previous.and_then(|p| p.pairs.get(&key))
                {
                    if old_published.len() != published.len()
                        || old_retained.len() != retained.len()
                    {
                        return Err("a pair reading changed its declared dimensions".into());
                    }
                    let published_changed = published
                        .iter()
                        .zip(old_published)
                        .filter(|(a, b)| a != b)
                        .count();
                    let retained_changed = retained
                        .iter()
                        .zip(old_retained)
                        .filter(|(a, b)| a != b)
                        .count();
                    let erased = published
                        .iter()
                        .zip(old_published)
                        .zip(retained.iter().zip(old_retained))
                        .filter(|((a, b), (c, d))| a == b && c != d)
                        .count();
                    line.push_str(&format!(" published_changed={published_changed} retained_changed={retained_changed} erased={erased}"));
                }
                lines.push(line);
                snapshot.pairs.insert(key, (published, retained));
            }
        }
    }
    for (index, census) in contact::turn_censuses(field, material)?.iter().enumerate() {
        let (from, to) = field.contacts()[index].ends();
        let kind = census.site.kind;
        let counts = census.site.census;
        let closed = if census.closed.orders.is_empty() {
            "none".to_owned()
        } else {
            census
                .closed
                .orders
                .iter()
                .map(|(n, count)| format!("{n}:{count}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        let dissipation = material
            .contact_dissipation(index)
            .entries()
            .iter()
            .filter(|x| !x.is_zero())
            .count();
        lines.push(format!("observed_contact section={section} contact={index} rings={from}-{to} kind={kind:?} rotation={} null={} boost={} closed={closed} open={} dissipation_nonzero={dissipation}", counts.rotation, counts.null, counts.boost, census.open()));
    }
    for ring in 0..field.rings().len() {
        let resonator = if material.ring_resonator(ring).is_some() {
            "present"
        } else {
            "none"
        };
        lines.push(format!(
            "observed_ring section={section} ring={ring} resonator={resonator}"
        ));
    }
    Ok((snapshot, lines))
}

/// Exact exterior nanoseconds by the declared grouping of the cell's phase deltas.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CellCost {
    pub ns: u128,
    pub kinds: [u128; 9],
}

const NAMES: [&str; 9] = [
    "clone",
    "admission",
    "refine",
    "compare",
    "deposit",
    "precision",
    "ingest",
    "close_ns",
    "rest",
];

impl CellCost {
    pub fn between(before: &WallTimes, after: &WallTimes, ns: u128) -> Self {
        let delta = |a: std::time::Duration, b: std::time::Duration| (b - a).as_nanos();
        let mut kinds = [0; 9];
        kinds[0] = delta(before.clone, after.clone);
        kinds[1] = delta(before.admission, after.admission);
        kinds[2] = delta(
            before.refine_read + before.release + before.resonators,
            after.refine_read + after.release + after.resonators,
        );
        kinds[3] = delta(
            before.compare_read
                + before.tree_transfer
                + before.tree_read
                + before.holon
                + before.pull_back
                + before.compose,
            after.compare_read
                + after.tree_transfer
                + after.tree_read
                + after.holon
                + after.pull_back
                + after.compose,
        );
        kinds[4] = delta(
            before.deposited + before.tree_deposit + before.normal_deposit + before.reread,
            after.deposited + after.tree_deposit + after.normal_deposit + after.reread,
        );
        kinds[5] = delta(before.precision, after.precision);
        kinds[6] = delta(before.ingest, after.ingest);
        kinds[7] = delta(before.close, after.close);
        kinds[8] = ns
            .checked_sub(kinds.iter().sum())
            .expect("cell phases lie inside their call");
        Self { ns, kinds }
    }

    pub fn cell_line(
        &self,
        section: usize,
        role: &str,
        at: usize,
        class: usize,
        receipt: &holonics::hnn::reference::observed::ObservedCellReceipt,
    ) -> String {
        let mut line = format!(
            "observed_cell section={section} role={role} at={at} class={class} cells={} commit={}->{} receiving_exponent={}->{} close={} ns={}",
            receipt.cells,
            receipt.comparison_commit,
            receipt.ingestion_commit,
            receipt.precision.before_exponent,
            receipt.precision.after_exponent,
            u8::from(receipt.close.is_some()),
            self.ns
        );
        for (name, value) in NAMES.iter().zip(self.kinds) {
            line.push_str(&format!(" {name}={value}"));
        }
        line
    }

    pub fn add(self, other: Self) -> Self {
        Self {
            ns: self.ns + other.ns,
            kinds: std::array::from_fn(|i| self.kinds[i] + other.kinds[i]),
        }
    }

    pub fn section_line(&self, section: usize, cells: u64) -> String {
        let exact = |n: u128| {
            format!(
                "{}+{}/{cells}",
                n / u128::from(cells),
                n % u128::from(cells)
            )
        };
        let mut line = format!(
            "observed_cost section={section} cells={cells} ns={}",
            exact(self.ns)
        );
        for (name, value) in NAMES.iter().zip(self.kinds) {
            line.push_str(&format!(" {name}={}", exact(value)));
        }
        line
    }
}

/// The declaration's exact ordering, without a potentially overflowing multiplication.
pub fn stops(section_ns: u128, cells: u64, bound: u128) -> bool {
    bound
        .checked_mul(u128::from(cells))
        .is_some_and(|limit| section_ns > limit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn cell_cost_groups_every_phase_once_and_keeps_exact_remainders() {
        let ns = Duration::from_nanos;
        let wall = WallTimes {
            clone: ns(1),
            admission: ns(2),
            refine_read: ns(3),
            release: ns(4),
            resonators: ns(5),
            compare_read: ns(6),
            tree_transfer: ns(7),
            tree_read: ns(8),
            holon: ns(9),
            pull_back: ns(10),
            compose: ns(11),
            deposited: ns(12),
            tree_deposit: ns(13),
            normal_deposit: ns(14),
            reread: ns(15),
            precision: ns(16),
            ingest: ns(17),
            close: ns(18),
        };
        let cost = CellCost::between(&WallTimes::default(), &wall, 200);
        assert_eq!(cost.kinds, [1, 2, 12, 51, 54, 16, 17, 18, 29]);
        assert_eq!(cost.kinds.iter().sum::<u128>(), cost.ns);
        assert_eq!(
            cost.section_line(7, 3),
            "observed_cost section=7 cells=3 ns=66+2/3 clone=0+1/3 admission=0+2/3 refine=4+0/3 compare=17+0/3 deposit=18+0/3 precision=5+1/3 ingest=5+2/3 close_ns=6+0/3 rest=9+2/3"
        );
        let twice = cost.add(cost);
        assert_eq!(twice.ns, 400);
        assert_eq!(twice.kinds, std::array::from_fn(|i| 2 * cost.kinds[i]));
    }
}
