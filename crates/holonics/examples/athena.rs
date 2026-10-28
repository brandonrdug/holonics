//! A continuing native text surface: one learner and one live current across turns and restarts.
//!
//! cargo run --release -p holonics --example athena --
//!   --model PATH/STATE.0 --state .local/athena/current --tokens 256
use holonics::hnn::tower::{TowerLearner, continuing::ContinuingTower};
use std::error::Error;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

struct Options {
    model: Option<PathBuf>,
    state: PathBuf,
    tokens: usize,
    agreement: u32,
    learn: bool,
    paired: bool,
    seed: u64,
    prompt: Option<String>,
    observe: Option<PathBuf>,
}
fn options() -> Result<Options> {
    let mut o = Options {
        model: None,
        state: PathBuf::from(".local/athena/current"),
        tokens: 256,
        agreement: 2,
        learn: true,
        paired: true,
        seed: SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos() as u64,
        prompt: None,
        observe: None,
    };
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        let key = &args[i];
        if key == "--raw" {
            o.paired = false;
            i += 1;
            continue;
        }
        if key == "--no-learn" {
            o.learn = false;
            i += 1;
            continue;
        }
        if key == "--help" || key == "-h" {
            println!(
                "athena --model LEARNER --state CURRENT [--tokens N] [--agreement N] [--seed N] [--no-learn] [--raw] [--prompt TEXT] [--observe FILE]\n\nResumes CURRENT if it exists. Commands: /status, /save, /learn on|off, /read PATH, /emit N, /grow FACTOR, /adopt LEARNER, /quit.\nThe native model supplies all released text; the surface does not call an external model."
            );
            std::process::exit(0);
        }
        let value = args.get(i + 1).ok_or("an option needs its value")?;
        match key.as_str() {
            "--model" => o.model = Some(value.into()),
            "--state" => o.state = value.into(),
            "--tokens" => o.tokens = value.parse()?,
            "--agreement" => o.agreement = value.parse()?,
            "--seed" => o.seed = value.parse()?,
            "--prompt" => o.prompt = Some(value.clone()),
            "--observe" => o.observe = Some(value.into()),
            _ => return Err(format!("unknown option {key}").into()),
        }
        i += 2;
    }
    if o.agreement == 0 {
        return Err("agreement must be positive".into());
    }
    Ok(o)
}
fn save(body: &ContinuingTower, path: &Path) -> Result<()> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent)?;
    }
    let temporary = path.with_extension(format!("next-{}", std::process::id()));
    let mut file = std::fs::File::create(&temporary)?;
    file.write_all(body.to_text().as_bytes())?;
    file.sync_all()?;
    std::fs::rename(&temporary, path)?;
    Ok(())
}
fn receive(body: &mut ContinuingTower, bytes: &[u8], learn: bool) -> Result<()> {
    let started = Instant::now();
    let classes: Vec<usize> = bytes.iter().map(|&b| b as usize).collect();
    if let Some(r) = body.receive(&classes, learn)? {
        eprintln!(
            "received={} learned={} elapsed_ms={}",
            bytes.len(),
            r.deposited,
            started.elapsed().as_millis()
        );
    }
    Ok(())
}
fn emit(body: &mut ContinuingTower, count: usize, agreement: u32) -> Result<()> {
    let started = Instant::now();
    let stop = (body.learner.tower.declaration.alphabet == 257).then_some(256);
    let classes = body.release(count, agreement, stop)?;
    let bytes: Vec<u8> = classes
        .into_iter()
        .filter(|&c| c < 256)
        .map(|c| c as u8)
        .collect();
    print!("{}", String::from_utf8_lossy(&bytes));
    if !bytes.ends_with(b"\n") {
        println!();
    }
    io::stdout().flush()?;
    eprintln!(
        "released={} elapsed_ms={}",
        bytes.len(),
        started.elapsed().as_millis()
    );
    Ok(())
}
fn read_file(body: &mut ContinuingTower, path: &Path, learn: bool) -> Result<()> {
    // Each paragraph is a learning comparison, while the native current continues
    // across every paragraph. The complete file is not retained by the model.
    let text = std::fs::read(path)?;
    let mut start = 0;
    for (i, pair) in text.windows(2).enumerate() {
        if pair == b"\n\n" && i + 2 > start {
            receive(body, &text[start..i + 2], learn)?;
            start = i + 2;
        }
    }
    if start < text.len() {
        receive(body, &text[start..], learn)?;
    }
    Ok(())
}
fn run() -> Result<()> {
    let mut o = options()?;
    let resumed = o.state.exists();
    let mut body = if resumed {
        ContinuingTower::from_text(&std::fs::read_to_string(&o.state)?)?
    } else {
        let model = o
            .model
            .as_ref()
            .ok_or("first use needs --model LEARNER; later uses resume --state CURRENT")?;
        ContinuingTower::new(
            TowerLearner::from_text(&std::fs::read_to_string(model)?)?,
            o.seed,
        )
    };
    if !(256..=257).contains(&body.learner.tower.declaration.alphabet) {
        return Err(
            "this text surface needs the octet alphabet, optionally with an end class".into(),
        );
    }
    eprintln!(
        "Athena native continuation: {} received={} released={} learning={}\nstate={}",
        if resumed { "resumed" } else { "opened" },
        body.received,
        body.released,
        o.learn,
        o.state.display()
    );
    if let Some(path) = &o.observe {
        read_file(&mut body, path, o.learn)?;
        save(&body, &o.state)?;
    }
    if let Some(prompt) = &o.prompt {
        receive(&mut body, prompt.as_bytes(), o.learn)?;
        if o.paired && body.learner.tower.declaration.alphabet == 257 {
            body.receive(&[256], o.learn)?;
        }
        emit(&mut body, o.tokens, o.agreement)?;
        save(&body, &o.state)?;
        return Ok(());
    }
    if o.observe.is_some() {
        return Ok(());
    }
    let stdin = io::stdin();
    let mut lines = stdin.lock().lines();
    loop {
        print!("you> ");
        io::stdout().flush()?;
        let Some(line) = lines.next() else {
            save(&body, &o.state)?;
            break;
        };
        let line = line?;
        if line == "/quit" {
            save(&body, &o.state)?;
            break;
        }
        if line == "/save" {
            save(&body, &o.state)?;
            eprintln!("saved");
            continue;
        }
        if line == "/status" {
            eprintln!(
                "received={} released={} pending={:?} levels={} modes={} learning={}",
                body.received,
                body.released,
                body.pending(),
                body.learner.tower.declaration.levels,
                body.learner.tower.declaration.modes,
                o.learn
            );
            continue;
        }
        if let Some(value) = line.strip_prefix("/learn ") {
            o.learn = match value {
                "on" => true,
                "off" => false,
                _ => {
                    eprintln!("use /learn on or /learn off");
                    continue;
                }
            };
            eprintln!("learning={}", o.learn);
            continue;
        }
        if let Some(factor) = line.strip_prefix("/grow ") {
            let factor: usize = match factor.parse() {
                Ok(n) => n,
                Err(_) => {
                    eprintln!("use /grow FACTOR");
                    continue;
                }
            };
            match body.grow(factor, o.seed) {
                Ok(()) => {
                    save(&body, &o.state)?;
                    eprintln!(
                        "grew current: width={} modes={} contacts={} material={}",
                        body.learner.tower.declaration.width,
                        body.learner.tower.declaration.modes,
                        body.learner.tower.declaration.contacts,
                        body.learner.tower.theta.len()
                    );
                }
                Err(e) => eprintln!("growth stopped: {e}"),
            }
            continue;
        }
        if let Some(path) = line.strip_prefix("/adopt ") {
            let result = (|| -> Result<()> {
                let learner = TowerLearner::from_text(&std::fs::read_to_string(path)?)?;
                body.adopt(learner)?;
                save(&body, &o.state)?;
                Ok(())
            })();
            match result {
                Ok(()) => eprintln!("adopted material; current retained"),
                Err(e) => eprintln!("adoption stopped: {e}"),
            }
            continue;
        }
        if let Some(path) = line.strip_prefix("/read ") {
            match read_file(&mut body, Path::new(path), o.learn) {
                Ok(()) => save(&body, &o.state)?,
                Err(e) => eprintln!("receive stopped: {e}"),
            }
            continue;
        }
        if let Some(count) = line.strip_prefix("/emit ") {
            let count: usize = match count.parse() {
                Ok(n) => n,
                Err(_) => {
                    eprintln!("use /emit N");
                    continue;
                }
            };
            print!("athena> ");
            match emit(&mut body, count, o.agreement) {
                Ok(()) => save(&body, &o.state)?,
                Err(e) => eprintln!("release stopped: {e}"),
            }
            continue;
        }
        let arrived = format!("{line}\n");
        match receive(&mut body, arrived.as_bytes(), o.learn) {
            Ok(()) => {}
            Err(e) => {
                eprintln!("receive stopped: {e}");
                continue;
            }
        }
        if o.paired && body.learner.tower.declaration.alphabet == 257 {
            body.receive(&[256], o.learn)?;
        }
        save(&body, &o.state)?;
        print!("athena> ");
        match emit(&mut body, o.tokens, o.agreement) {
            Ok(()) => save(&body, &o.state)?,
            Err(e) => eprintln!("release stopped: {e}"),
        }
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("Athena: {e}");
        std::process::exit(1);
    }
}
