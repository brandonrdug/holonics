//! Bounded host consumer of the native observed-cell path with receiving-precision publication.
//! Section/role labels are exterior provenance, never native semantic IDs.
//! The fixed-precision control is matched and explicit. No checkpoint resume, GPU or
//! indefinite-capacity claim.
use super::*;
use holonics::hnn::reference::observed::ObservedCellReceipt;
use holonics::hnn::reference::{Reference, Resident};

struct ContinuingOptions {
    learn: String,
    count: Option<usize>,
    population: u64,
    release_cells: usize,
    keys: String,
    precision: PrecisionPath,
    stop_above_ns_per_cell: Option<u128>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrecisionPath {
    ObservedReceivingPublication,
    FixedPrecisionControl,
}

fn parse(args: &[String]) -> Result<ContinuingOptions> {
    let mut learn = None;
    let mut count = None;
    let mut population = None;
    let mut cap = None;
    let mut keys = None;
    let mut precision = PrecisionPath::ObservedReceivingPublication;
    let mut stop_above_ns_per_cell = None;
    let mut at = 0;
    while at < args.len() {
        let option = args[at].as_str();
        if option == "--fixed-precision-control" {
            precision = PrecisionPath::FixedPrecisionControl;
            at += 1;
            continue;
        }
        if !matches!(
            option,
            "--learn"
                | "--learn-count"
                | "--population"
                | "--max-release-octets"
                | "--keys"
                | "--stop-above-ns-per-cell"
        ) {
            return Err(format!("{option} is unsupported in --observed-continuing: bounded mode has no precision level/rate knob; checkpoint/resume and section read/release options are incompatible with its open moment").into());
        }
        let value = args
            .get(at + 1)
            .ok_or_else(|| format!("{option} needs a value"))?;
        match option {
            "--learn" => learn = Some(value.clone()),
            "--learn-count" => count = Some(value.parse()?),
            "--population" => population = Some(value.parse()?),
            "--max-release-octets" => cap = Some(value.parse::<usize>()?),
            "--keys" => keys = Some(value.clone()),
            "--stop-above-ns-per-cell" => {
                let value = value.parse::<u128>()?;
                if value == 0 {
                    return Err("--stop-above-ns-per-cell must be positive".into());
                }
                stop_above_ns_per_cell = Some(value);
            }
            _ => unreachable!(),
        }
        at += 2;
    }
    let population = population
        .ok_or("--observed-continuing requires explicit --population before frames are read")?;
    if population == 0 {
        return Err("--population must be positive".into());
    }
    let cap = cap.ok_or(
        "--observed-continuing requires explicit --max-release-octets before frames are read",
    )?;
    if cap == 0 {
        return Err("--max-release-octets must be positive".into());
    }
    Ok(ContinuingOptions {
        learn: learn.ok_or("--observed-continuing requires --learn HLSN1")?,
        count,
        population,
        release_cells: cap.checked_mul(2).ok_or("release cap overflows cells")?,
        keys: keys.ok_or("--observed-continuing requires --keys for native release draws")?,
        precision,
        stop_above_ns_per_cell,
    })
}

fn mounted(port: &Reference, population: u64) -> Result<(Resident, PairingDeclaration)> {
    // Do not scan content or silently raise the declared horizon to located capacity.
    let field = field(population)?;
    let pairing = PairingDeclaration::Family {
        table: (0..CLASSES).map(|c| (c, c ^ 1)).collect(),
    };
    let material =
        PairedCarrier::found(&field, Constitution::initial(&field, BUDGET)?, 0, &pairing)?.0;
    Ok((
        port.mount_with(&field, &Current::at_rest(&field), material)?,
        pairing,
    ))
}

#[cfg(test)]
fn deliver(
    port: &Reference,
    resident: &mut Resident,
    pairing: &PairingDeclaration,
    precision: PrecisionPath,
    cells: &[usize],
    mut receipt: impl FnMut(usize, &ObservedCellReceipt),
) -> Result<()> {
    deliver_measured(
        port,
        resident,
        pairing,
        precision,
        cells,
        |_, class, native, _| receipt(class, native),
    )
}

fn deliver_measured(
    port: &Reference,
    resident: &mut Resident,
    pairing: &PairingDeclaration,
    precision: PrecisionPath,
    cells: &[usize],
    mut receipt: impl FnMut(usize, usize, &ObservedCellReceipt, readings::CellCost),
) -> Result<()> {
    for (at, &class) in cells.iter().enumerate() {
        let before = *resident.wall();
        let started = Instant::now();
        let native = match precision {
            PrecisionPath::ObservedReceivingPublication => port
                .observe_cell_continuing_with_receiving_precision(resident, pairing, class, None)?,
            PrecisionPath::FixedPrecisionControl => {
                port.observe_cell_continuing(resident, pairing, class, None)?
            }
        };
        let ns = started.elapsed().as_nanos();
        let cost = readings::CellCost::between(&before, resident.wall(), ns);
        receipt(at, class, &native, cost);
    }
    Ok(())
}

/// Immutable trunk boundary: only the clone receives native generation operations.
/// No generated class is compared or deposited. No special answer parsing or repair.
fn release_fork(
    port: &Reference,
    trunk: &Resident,
    pairing: &PairingDeclaration,
    cap: usize,
    keys: &mut KeyStream,
) -> Result<(Vec<usize>, &'static str)> {
    let mut fork = trunk.clone();
    let (moment, _) = fork
        .continuing()
        .ok_or("question end has no continuing moment")?;
    let mut classes = Vec::new();
    for _ in 0..cap {
        if fork
            .moment(&moment)
            .ok_or("continuing moment disappeared")?
            .cells()
            >= fork.field().population()
        {
            return Ok((classes, "population_refusal"));
        }
        let phases = fork
            .admitted()
            .first()
            .ok_or("no admitted receiver")?
            .clone();
        let (pending, _) = port.refine(&mut fork, &moment, &phases)?;
        let drawn = port
            .release_cells(&mut fork, &pending, CellLaw::Draw(keys))?
            .forward
            .into_present()
            .ok_or("native draw returned no cells")?;
        port.discard(&mut fork, Handle::Pending(pending))?;
        let Some(class) = drawn
            .cells
            .first()
            .ok_or("native draw decided no cell")?
            .class()
        else {
            return Ok((classes, "held"));
        };
        let encoded = PairedObservation::admit(fork.field(), fork.constitution(), pairing)?
            .encode(&[class])?;
        let (_, receipt) = port.ingest(&mut fork, Some(&moment), &encoded)?;
        let consumed = receipt
            .forward
            .into_present()
            .ok_or("ingest returned no receipt")?;
        if consumed.cells != 1 {
            return Err("release must ingest exactly one native class".into());
        }
        if consumed.carry_out {
            let family = fork.admitted().to_vec();
            port.close_aeon(&mut fork, &family)?;
        }
        classes.push(class);
    }
    Ok((classes, "declared_cap"))
}

#[cfg(test)]
fn section(
    port: &Reference,
    resident: &mut Resident,
    pairing: &PairingDeclaration,
    precision: PrecisionPath,
    input: &Section,
    index: usize,
    cap: usize,
    keys: &mut KeyStream,
    mut receipt: impl FnMut(&str, usize, &ObservedCellReceipt),
) -> Result<(Vec<usize>, &'static str)> {
    let (released, stop, _) = section_measured(
        port,
        resident,
        pairing,
        precision,
        input,
        index,
        cap,
        keys,
        |role, _, class, native, _| receipt(role, class, native),
        |_, _, _| {},
    )?;
    Ok((released, stop))
}

fn section_measured(
    port: &Reference,
    resident: &mut Resident,
    pairing: &PairingDeclaration,
    precision: PrecisionPath,
    input: &Section,
    index: usize,
    cap: usize,
    keys: &mut KeyStream,
    mut receipt: impl FnMut(&str, usize, usize, &ObservedCellReceipt, readings::CellCost),
    mut release_receipt: impl FnMut(&[usize], &'static str, u128),
) -> Result<(Vec<usize>, &'static str, u128)> {
    // Only the delivered source is charted before release. The answer is not encoded,
    // counted or used to choose any operand until after this fork has returned.
    deliver_measured(
        port,
        resident,
        pairing,
        precision,
        &input.source_cells(index)?,
        |at, class, native, cost| receipt("source", at, class, native, cost),
    )?;
    let started = Instant::now();
    let released = release_fork(port, resident, pairing, cap, keys)?;
    let release_ns = started.elapsed().as_nanos();
    // Publish the completed exterior release before any later answer refusal can obscure it.
    release_receipt(&released.0, released.1, release_ns);
    deliver_measured(
        port,
        resident,
        pairing,
        precision,
        &input.target_cells(index)?,
        |at, class, native, cost| receipt("answer", at, class, native, cost),
    )?;
    Ok((released.0, released.1, release_ns))
}

pub fn run(port: &Reference, args: &[String]) -> Result<()> {
    let options = parse(args)?;
    let started = Instant::now();
    let (mut resident, pairing) = mounted(port, options.population)?;
    let mut keys = KeyStream::new(read(&options.keys)?, RELEASE_KEY_BYTES)?;
    // Both horizon and release cap are fixed before even parsing a frame.
    let mut frames = sections_of(Some(&options.learn), None)?;
    if let Some(count) = options.count {
        if count > frames.len() {
            return Err("--learn-count exceeds the declared file's sections".into());
        }
        frames.truncate(count);
    }
    println!("observed_mount elapsed_ns={}", started.elapsed().as_nanos());
    let started = Instant::now();
    let (mut previous, lines) = readings::lines(&resident, resident.field(), "mount", None)?;
    for line in lines {
        println!("{line}");
    }
    println!(
        "observed_readings section=mount elapsed_ns={}",
        started.elapsed().as_nanos()
    );
    println!(
        "observed_continuing bounded=true precision_path={:?} open_moment=true checkpoint_resume=false gpu=false population={} max_release_cells={} provenance=exterior",
        options.precision, options.population, options.release_cells
    );
    for (index, input) in frames.iter().enumerate() {
        let mut cost = readings::CellCost::default();
        let mut cells = 0u64;
        section_measured(
            port,
            &mut resident,
            &pairing,
            options.precision,
            input,
            index,
            options.release_cells,
            &mut keys,
            |role, at, class, native, measured| {
                println!("{}", measured.cell_line(index, role, at, class, native));
                cost = cost.add(measured);
                cells += 1;
            },
            |released, stop, release_ns| {
                println!(
                    "observed_release section={index} classes={released:?} stop={stop} text={:?} elapsed_ns={release_ns}",
                    shown(&sections::pieces_of(released))
                )
            },
        )?;
        if cells > 0 {
            println!("{}", cost.section_line(index, cells));
        }
        let started = Instant::now();
        let (snapshot, lines) = readings::lines(
            &resident,
            resident.field(),
            &index.to_string(),
            Some(&previous),
        )?;
        previous = snapshot;
        for line in lines {
            println!("{line}");
        }
        println!(
            "observed_readings section={index} elapsed_ns={}",
            started.elapsed().as_nanos()
        );
        if let Some(bound) = options.stop_above_ns_per_cell {
            if readings::stops(cost.ns, cells, bound) {
                println!(
                    "observed_stop section={index} measured_ns={} bound_ns={}",
                    cost.ns,
                    bound * u128::from(cells)
                );
                return Err("section exceeded its declared per-cell bound".into());
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn args(extra: &[&str]) -> Vec<String> {
        ["--learn", "unread.hlsn", "--keys", "unread.keys"]
            .into_iter()
            .chain(extra.iter().copied())
            .map(str::to_owned)
            .collect()
    }
    #[test]
    fn explicit_bounds_and_incompatible_options_refuse_before_io() {
        assert!(parse(&args(&[])).is_err());
        assert!(parse(&args(&["--population", "65536"])).is_err());
        assert!(parse(&args(&["--max-release-octets", "1"])).is_err());
        let valid = args(&["--population", "65536", "--max-release-octets", "1"]);
        assert!(parse(&valid).is_ok());
        assert_eq!(
            parse(&valid).unwrap().precision,
            PrecisionPath::ObservedReceivingPublication
        );
        let fixed = [valid.clone(), vec!["--fixed-precision-control".into()]].concat();
        assert_eq!(
            parse(&fixed).unwrap().precision,
            PrecisionPath::FixedPrecisionControl
        );
        let fixed_with_value = [fixed.clone(), vec!["60".into()]].concat();
        assert!(parse(&fixed_with_value).is_err(), "no precision knob");
        assert!(
            mounted(&Reference::new(4, BUDGET), 1).is_err(),
            "never silently enlarge population"
        );
        for flag in [
            "--checkpoint-in",
            "--checkpoint-dir",
            "--checkpoint-latest",
            "--checkpoint-every",
            "--arrival-context",
            "--precision",
            "--read",
            "--release",
            "--learn-from",
        ] {
            let mut rejected = valid.clone();
            rejected.push(flag.into());
            rejected.push("1".into());
            assert!(parse(&rejected).is_err(), "{flag}");
        }
        assert_eq!(super::super::options(&[]).unwrap().max_release_octets, 1228);
        assert!(super::super::options(&["--population".into(), "65536".into()]).is_ok());
    }
    fn two_sections_match_direct_primitive_and_release_keeps_trunk_exact(precision: PrecisionPath) {
        let port = Reference::new(4, BUDGET);
        let inputs = [
            Section {
                passages: vec![sections::Passage::Octets(vec![b'A'])],
                target: vec![b'B'],
            },
            Section {
                passages: vec![sections::Passage::Octets(vec![b'C'])],
                target: vec![b'D'],
            },
        ];
        let sequence: Vec<_> = inputs
            .iter()
            .enumerate()
            .flat_map(|(i, s)| {
                s.source_cells(i)
                    .unwrap()
                    .into_iter()
                    .chain(s.target_cells(i).unwrap())
            })
            .collect();
        // Each arm is the same two-section resident and is replayed through its exact direct
        // primitive. This keeps both precision paths on the same delivered classes and moment.
        {
            let (mut split, pairing) = mounted(&port, 65536).unwrap();
            let mut direct = split.clone();
            let mut keys = KeyStream::new(vec![0; 256], RELEASE_KEY_BYTES).unwrap();
            let mut received = Vec::new();
            let mut roles = [0; 2];
            for (index, input) in inputs.iter().enumerate() {
                let released = section(
                    &port,
                    &mut split,
                    &pairing,
                    precision,
                    input,
                    index,
                    2,
                    &mut keys,
                    |role, _, native| {
                        roles[usize::from(role == "answer")] += 1;
                        received.push(native.clone());
                    },
                )
                .unwrap();
                assert_eq!(released.0.len(), 2);
                assert_eq!(released.1, "declared_cap");
            }
            let direct_receipts: Vec<_> = sequence
                .iter()
                .map(|&class| match precision {
                    PrecisionPath::ObservedReceivingPublication => port
                        .observe_cell_continuing_with_receiving_precision(
                            &mut direct,
                            &pairing,
                            class,
                            None,
                        )
                        .unwrap(),
                    PrecisionPath::FixedPrecisionControl => port
                        .observe_cell_continuing(&mut direct, &pairing, class, None)
                        .unwrap(),
                })
                .collect();
            assert_eq!(roles, [8, 8]);
            assert_eq!(received, direct_receipts, "{precision:?} receipt replay");
            // Independent executions accrue different exterior wall-clock timings.
            // Compare every other resident field, including handles, caches and carry.
            fn without_wall(resident: &Resident) -> String {
                let text = format!("{resident:?}");
                let (before, rest) = text.split_once("wall: WallTimes {").unwrap();
                let (_, after) = rest.split_once('}').unwrap();
                format!("{before}wall: <exterior timing>{after}")
            }
            assert!(
                without_wall(&split) == without_wall(&direct),
                "{precision:?} native resident fields differ"
            );
            assert_eq!(received.last().unwrap().cells, 16);
            let before = format!("{split:?}");
            let released = release_fork(&port, &split, &pairing, 2, &mut keys).unwrap();
            assert_eq!(released.0.len(), 2);
            assert_eq!(released.1, "declared_cap");
            assert_eq!(
                format!("{split:?}"),
                before,
                "{precision:?} fork changed trunk"
            );
        }
    }
    #[test]
    fn integrated_two_sections_match_direct_primitive_and_release_keeps_trunk_exact() {
        two_sections_match_direct_primitive_and_release_keeps_trunk_exact(
            PrecisionPath::ObservedReceivingPublication,
        );
    }
    #[test]
    fn fixed_control_two_sections_match_direct_primitive_and_release_keeps_trunk_exact() {
        two_sections_match_direct_primitive_and_release_keeps_trunk_exact(
            PrecisionPath::FixedPrecisionControl,
        );
    }
    #[test]
    fn horizon_refuses_both_observation_and_fork_without_trunk_change() {
        let port = Reference::new(4, BUDGET);
        let (opening, _) = mounted(&port, 65536).unwrap();
        let horizon = opening.field().capacity().n_star();
        println!("declared horizon={horizon}; native ingestion only fills refusal fixture");
        let (mut trunk, pairing) = mounted(&port, horizon).unwrap();
        let encoded = PairedObservation::admit(trunk.field(), trunk.constitution(), &pairing)
            .unwrap()
            .encode(&vec![0; horizon as usize - 1])
            .unwrap();
        ingest(&port, &mut trunk, None, &encoded, &mut Cost::default()).unwrap();
        let before = format!("{trunk:?}");
        let mut keys = KeyStream::new(vec![0; 128], RELEASE_KEY_BYTES).unwrap();
        let near = release_fork(&port, &trunk, &pairing, 2, &mut keys).unwrap();
        assert_eq!(near.0.len(), 1);
        assert_eq!(near.1, "population_refusal");
        assert!(
            before == format!("{trunk:?}"),
            "near-horizon fork changed trunk"
        );
        deliver(
            &port,
            &mut trunk,
            &pairing,
            PrecisionPath::ObservedReceivingPublication,
            &[0],
            |_, r| assert_eq!(r.cells, horizon),
        )
        .unwrap();
        let before = format!("{trunk:?}");
        assert_eq!(
            release_fork(&port, &trunk, &pairing, 2, &mut keys).unwrap(),
            (Vec::new(), "population_refusal")
        );
        assert!(
            deliver(
                &port,
                &mut trunk,
                &pairing,
                PrecisionPath::ObservedReceivingPublication,
                &[0],
                |_, _| {}
            )
            .is_err()
        );
        assert!(
            before == format!("{trunk:?}"),
            "horizon refusal changed trunk"
        );
    }
    #[test]
    fn answer_variants_cannot_leak_before_question_end_release() {
        let port = Reference::new(4, BUDGET);
        let (opening, pairing) = mounted(&port, 65536).unwrap();
        let mut releases = Vec::new();
        let mut prefixes = Vec::new();
        for answer in [vec![b'X'], vec![b'Y', b'Z']] {
            let mut trunk = opening.clone();
            let mut keys = KeyStream::new(vec![0; 256], RELEASE_KEY_BYTES).unwrap();
            let input = Section {
                passages: vec![sections::Passage::Octets(vec![b'A'])],
                target: answer,
            };
            let mut prefix = Vec::new();
            let released = section(
                &port,
                &mut trunk,
                &pairing,
                PrecisionPath::ObservedReceivingPublication,
                &input,
                0,
                2,
                &mut keys,
                |role, _, receipt| {
                    if role == "source" {
                        prefix.push(receipt.clone());
                    }
                },
            )
            .unwrap();
            // section releases from the source before obtaining/encoding any target class.
            prefixes.push(prefix);
            releases.push(released);
        }
        assert_eq!(prefixes[0], prefixes[1]);
        assert_eq!(releases[0], releases[1]);
    }
}

#[cfg(test)]
mod reading_tests {
    use super::*;

    #[test]
    fn an_observed_cells_wall_lies_inside_its_call() {
        let port = Reference::new(4, BUDGET);
        let (mut resident, pairing) = mounted(&port, 65536).unwrap();
        let before = *resident.wall();
        let started = Instant::now();
        port.observe_cell_continuing_with_receiving_precision(&mut resident, &pairing, 0, None)
            .unwrap();
        assert!(resident.wall().total() - before.total() <= started.elapsed());
        assert!(resident.wall().clone > before.clone);
        assert!(resident.wall().admission > before.admission);
    }

    #[test]
    fn stops_is_an_exact_ordering() {
        for (u, n) in [(1, 1), (123456789, 566), (u128::MAX / 10, 9)] {
            assert!(!readings::stops(u * n as u128, n, u));
            assert!(readings::stops(u * n as u128 + 1, n, u));
        }
        assert!(!readings::stops(u128::MAX, 2, u128::MAX));
    }

    #[test]
    fn readings_are_exact_and_repeat() {
        let execute = || {
            let port = Reference::new(4, BUDGET);
            let (mut resident, pairing) = mounted(&port, 65536).unwrap();
            let mut previous = None;
            let mut all = Vec::new();
            let (snapshot, lines) =
                readings::lines(&resident, resident.field(), "mount", None).unwrap();
            all.extend(lines);
            previous.replace(snapshot);
            let mut keys = KeyStream::new(vec![0; 256], RELEASE_KEY_BYTES).unwrap();
            for (index, input) in [
                Section {
                    passages: vec![sections::Passage::Octets(vec![b'A'])],
                    target: vec![b'B'],
                },
                Section {
                    passages: vec![sections::Passage::Octets(vec![b'C'])],
                    target: vec![b'D'],
                },
            ]
            .iter()
            .enumerate()
            {
                section_measured(
                    &port,
                    &mut resident,
                    &pairing,
                    PrecisionPath::ObservedReceivingPublication,
                    input,
                    index,
                    2,
                    &mut keys,
                    |role, at, class, native, cost| {
                        let line = cost.cell_line(index, role, at, class, native);
                        all.push(line.split(" ns=").next().unwrap().to_owned());
                    },
                    |_, _, _| {},
                )
                .unwrap();
                let (snapshot, lines) = readings::lines(
                    &resident,
                    resident.field(),
                    &index.to_string(),
                    previous.as_ref(),
                )
                .unwrap();
                previous = Some(snapshot);
                all.extend(lines);
            }
            all
        };
        assert_eq!(execute(), execute());
    }

    #[test]
    fn contact_census_partitions_the_rotations() {
        let port = Reference::new(4, BUDGET);
        let (mut resident, pairing) = mounted(&port, 65536).unwrap();
        let inputs = [
            Section {
                passages: vec![sections::Passage::Octets(vec![b'A'])],
                target: vec![b'B'],
            },
            Section {
                passages: vec![sections::Passage::Octets(vec![b'C'])],
                target: vec![b'D'],
            },
        ];
        let mut keys = KeyStream::new(vec![0; 256], RELEASE_KEY_BYTES).unwrap();
        for i in 0..=inputs.len() {
            let readings =
                holonics::hnn::contact::turn_censuses(resident.field(), resident.constitution())
                    .unwrap();
            assert_eq!(readings.len(), 2);
            for read in readings {
                assert_eq!(read.closed.total() + read.open(), read.site.census.rotation);
                assert_eq!(read.site.census.boost, 0);
            }
            let (_, lines) = readings::lines(&resident, resident.field(), "check", None).unwrap();
            assert_eq!(
                lines
                    .iter()
                    .filter(|x| x.starts_with("observed_ring ") && x.ends_with("resonator=none"))
                    .count(),
                resident.field().rings().len()
            );
            if let Some(input) = inputs.get(i) {
                section(
                    &port,
                    &mut resident,
                    &pairing,
                    PrecisionPath::ObservedReceivingPublication,
                    input,
                    i,
                    2,
                    &mut keys,
                    |_, _, _| {},
                )
                .unwrap();
            }
        }
    }

    #[test]
    fn founded_pair_outputs_are_unpublished() {
        let port = Reference::new(4, BUDGET);
        let (resident, _) = mounted(&port, 65536).unwrap();
        let (_, lines) = readings::lines(&resident, resident.field(), "mount", None).unwrap();
        let outputs: Vec<_> = lines
            .iter()
            .filter(|line| line.contains(" family=e "))
            .collect();
        assert!(!outputs.is_empty());
        assert!(
            outputs
                .iter()
                .all(|line| line.contains(" published_nonzero=0 "))
        );
    }

    #[test]
    fn stop_bound_is_positive_and_requires_a_value() {
        let args = |tail: &[&str]| {
            [
                "--learn",
                "unread.hlsn",
                "--keys",
                "unread.keys",
                "--population",
                "12552",
                "--max-release-octets",
                "64",
            ]
            .into_iter()
            .chain(tail.iter().copied())
            .map(str::to_owned)
            .collect::<Vec<_>>()
        };
        assert_eq!(
            parse(&args(&["--stop-above-ns-per-cell", "15"]))
                .unwrap()
                .stop_above_ns_per_cell,
            Some(15)
        );
        assert!(parse(&args(&["--stop-above-ns-per-cell", "0"])).is_err());
        assert!(parse(&args(&["--stop-above-ns-per-cell"])).is_err());
    }
}
