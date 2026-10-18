//! Bounded host consumer of the native observed-cell path with receiving/source precision publication.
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrecisionPath {
    ObservedPublication,
    FixedPrecisionControl,
}

fn parse(args: &[String]) -> Result<ContinuingOptions> {
    let mut learn = None;
    let mut count = None;
    let mut population = None;
    let mut cap = None;
    let mut keys = None;
    let mut precision = PrecisionPath::ObservedPublication;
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
            "--learn" | "--learn-count" | "--population" | "--max-release-octets" | "--keys"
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

fn deliver(
    port: &Reference,
    resident: &mut Resident,
    pairing: &PairingDeclaration,
    precision: PrecisionPath,
    cells: &[usize],
    mut receipt: impl FnMut(usize, &ObservedCellReceipt),
) -> Result<()> {
    for &class in cells {
        let next_cell = resident
            .continuing()
            .and_then(|(moment, _)| resident.moment(&moment))
            .map_or(1, |moment| moment.cells().saturating_add(1));
        let started = Instant::now();
        let result = match precision {
            PrecisionPath::ObservedPublication => {
                port.observe_cell_continuing_with_precision(resident, pairing, class, None)
            }
            PrecisionPath::FixedPrecisionControl => {
                port.observe_cell_continuing(resident, pairing, class, None)
            }
        };
        let cell_ns = started.elapsed().as_nanos();
        let state_bits = resident.state_bits();
        let native = match result {
            Ok(native) => native,
            Err(error) => {
                println!("observed_cell cell={next_cell} cell_ns={cell_ns} state_bits={state_bits} refusal={error}");
                return Err(error.into());
            }
        };
        let events: Vec<_> = native
            .precision
            .source
            .iter()
            .map(|event| (event.ring(), event.levels(), event.erased().len()))
            .collect();
        let nonzero: Vec<_> = native
            .precision
            .pair_read_after
            .iter()
            .map(|(ring, offsets)| {
                (
                    *ring,
                    offsets
                        .iter()
                        .map(|(offset, read)| {
                            (
                                *offset,
                                read.iter().filter(|entry| !entry.is_zero()).count(),
                            )
                        })
                        .collect::<Vec<_>>(),
                )
            })
            .collect();
        println!(
            "observed_cell cell={} cell_ns={cell_ns} state_bits={state_bits} source_exponents={:?}→{:?} source_events_ring_levels_erased={events:?} pair_read_nonzero={nonzero:?}",
            native.cells,
            native.precision.source_exponent_before,
            native.precision.source_exponent_after
        );
        receipt(class, &native);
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
    // Only the delivered source is charted before release. The answer is not encoded,
    // counted or used to choose any operand until after this fork has returned.
    deliver(
        port,
        resident,
        pairing,
        precision,
        &input.source_cells(index)?,
        |class, native| receipt("source", class, native),
    )?;
    let (released, stop) = release_fork(port, resident, pairing, cap, keys)?;
    println!(
        "observed_release section={index} classes={released:?} stop={stop} text={:?}",
        shown(&sections::pieces_of(&released))
    );
    deliver(
        port,
        resident,
        pairing,
        precision,
        &input.target_cells(index)?,
        |class, native| receipt("answer", class, native),
    )?;
    Ok((released, stop))
}

pub fn run(port: &Reference, args: &[String]) -> Result<()> {
    let options = parse(args)?;
    let (mut resident, pairing) = mounted(port, options.population)?;
    let mut keys = KeyStream::new(read(&options.keys)?, RELEASE_KEY_BYTES)?;
    // Both horizon and release cap are fixed before even parsing a frame.
    let frames = sections_of(Some(&options.learn), options.count)?;
    println!(
        "observed_continuing bounded=true precision_path={:?} open_moment=true checkpoint_resume=false gpu=false population={} max_release_cells={} provenance=exterior",
        options.precision, options.population, options.release_cells
    );
    let mut source_trajectory = Vec::new();
    for (index, input) in frames.iter().enumerate() {
        let started = Instant::now();
        let section_result = section(
            port,
            &mut resident,
            &pairing,
            options.precision,
            input,
            index,
            options.release_cells,
            &mut keys,
            |_, _, native| {
                source_trajectory
                    .push((native.cells, native.precision.source_exponent_after.clone()));
            },
        );
        let (_released, _stop) = match section_result {
            Ok(released) => released,
            Err(error) => {
                println!("observed_source_exponent_trajectory={source_trajectory:?}");
                return Err(error);
            }
        };
        let (moment, _) = resident
            .continuing()
            .ok_or("continuing moment disappeared")?;
        println!(
            "observed_section section={index} delivered={} elapsed_ms={}",
            resident
                .moment(&moment)
                .ok_or("continuing moment disappeared")?
                .cells(),
            started.elapsed().as_millis()
        );
    }
    println!("observed_source_exponent_trajectory={source_trajectory:?}");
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
            PrecisionPath::ObservedPublication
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
                    PrecisionPath::ObservedPublication => port
                        .observe_cell_continuing_with_precision(&mut direct, &pairing, class, None)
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
            PrecisionPath::ObservedPublication,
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
            PrecisionPath::ObservedPublication,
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
                PrecisionPath::ObservedPublication,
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
                PrecisionPath::ObservedPublication,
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
