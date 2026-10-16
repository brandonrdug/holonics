//! Bounded fixed-precision host consumer of the native observed-cell path.
//! Section/role labels are exterior provenance, never native semantic IDs.
//! No precision publication, checkpoint resume, GPU or indefinite-capacity claim.
use super::*;
use holonics::hnn::reference::observed::ObservedCellReceipt;
use holonics::hnn::reference::{Reference, Resident};

struct ContinuingOptions {
    learn: String,
    count: Option<usize>,
    population: u64,
    release_cells: usize,
    keys: String,
}

fn parse(args: &[String]) -> Result<ContinuingOptions> {
    let mut learn = None;
    let mut count = None;
    let mut population = None;
    let mut cap = None;
    let mut keys = None;
    let mut at = 0;
    while at < args.len() {
        let option = args[at].as_str();
        if !matches!(
            option,
            "--learn" | "--learn-count" | "--population" | "--max-release-octets" | "--keys"
        ) {
            return Err(format!("{option} is unsupported in --observed-continuing: bounded fixed-precision mode; precision changes, checkpoint/resume and section read/release options are incompatible with its open moment").into());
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
    cells: &[usize],
    mut receipt: impl FnMut(usize, &ObservedCellReceipt),
) -> Result<()> {
    for &class in cells {
        let native = port.observe_cell_continuing(resident, pairing, class, None)?;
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
        &input.source_cells(index)?,
        |class, native| receipt("source", class, native),
    )?;
    let released = release_fork(port, resident, pairing, cap, keys)?;
    deliver(
        port,
        resident,
        pairing,
        &input.target_cells(index)?,
        |class, native| receipt("answer", class, native),
    )?;
    Ok(released)
}

pub fn run(port: &Reference, args: &[String]) -> Result<()> {
    let options = parse(args)?;
    let (mut resident, pairing) = mounted(port, options.population)?;
    let mut keys = KeyStream::new(read(&options.keys)?, RELEASE_KEY_BYTES)?;
    // Both horizon and release cap are fixed before even parsing a frame.
    let frames = sections_of(Some(&options.learn), options.count)?;
    println!(
        "observed_continuing bounded=true precision=fixed open_moment=true checkpoint_resume=false gpu=false population={} max_release_cells={} provenance=exterior",
        options.population, options.release_cells
    );
    for (index, input) in frames.iter().enumerate() {
        let started = Instant::now();
        let (released, stop) = section(
            port,
            &mut resident,
            &pairing,
            input,
            index,
            options.release_cells,
            &mut keys,
            |role, class, native| {
                println!(
                    "observed section={index} role={role} class={class} delivered={} native={native:?}",
                    native.cells
                );
            },
        )?;
        println!(
            "observed_release section={index} classes={released:?} stop={stop} text={:?}",
            shown(&sections::pieces_of(&released))
        );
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
    #[test]
    fn two_sections_equal_raw_delivery_and_release_keeps_trunk_exact() {
        let port = Reference::new(4, BUDGET);
        let (mut split, pairing) = mounted(&port, 65536).unwrap();
        let mut raw = split.clone();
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
        let mut received = Vec::new();
        let mut roles = [0; 2];
        for (index, input) in inputs.iter().enumerate() {
            let released = section(
                &port,
                &mut split,
                &pairing,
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
        let raw_receipts: Vec<_> = sequence
            .iter()
            .map(|&class| {
                port.observe_cell_continuing(&mut raw, &pairing, class, None)
                    .unwrap()
            })
            .collect();
        assert_eq!(roles, [8, 8]);
        assert_eq!(received, raw_receipts);
        // Independent executions accrue different exterior wall-clock timings.
        // Compare every other resident field, including handles, caches and carry.
        fn without_wall(resident: &Resident) -> String {
            let text = format!("{resident:?}");
            let (before, rest) = text.split_once("wall: WallTimes {").unwrap();
            let (_, after) = rest.split_once('}').unwrap();
            format!("{before}wall: <exterior timing>{after}")
        }
        assert!(
            without_wall(&split) == without_wall(&raw),
            "native resident fields differ"
        );
        assert_eq!(received.last().unwrap().cells, 16);
        let before = format!("{split:?}");
        let released = release_fork(&port, &split, &pairing, 2, &mut keys).unwrap();
        assert_eq!(released.0.len(), 2);
        assert_eq!(released.1, "declared_cap");
        assert!(
            before == format!("{split:?}"),
            "fork changed the exact trunk"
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
        deliver(&port, &mut trunk, &pairing, &[0], |_, r| {
            assert_eq!(r.cells, horizon)
        })
        .unwrap();
        let before = format!("{trunk:?}");
        assert_eq!(
            release_fork(&port, &trunk, &pairing, 2, &mut keys).unwrap(),
            (Vec::new(), "population_refusal")
        );
        assert!(deliver(&port, &mut trunk, &pairing, &[0], |_, _| {}).is_err());
        assert!(
            before == format!("{trunk:?}"),
            "horizon refusal changed trunk"
        );
    }
    #[test]
    fn unseen_answer_suffix_cannot_change_question_release() {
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
            releases.push(
                section(
                    &port,
                    &mut trunk,
                    &pairing,
                    &input,
                    0,
                    2,
                    &mut keys,
                    |role, _, r| {
                        if role == "source" {
                            prefix.push(r.clone());
                        }
                    },
                )
                .unwrap(),
            );
            prefixes.push(prefix);
        }
        assert_eq!(prefixes[0], prefixes[1]);
        assert_eq!(releases[0], releases[1]);
    }
}
