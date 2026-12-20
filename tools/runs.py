#!/usr/bin/env python3
"""Dispatch runs that outlive the agent (Brandon, November 7 18:23: runs "fully complete without being attached as
processes to the Claude app and your thread's lifetime").

A run is a transient systemd user service, so the user manager is its parent (lingering is on), never the agent's shell. A
scope made by `systemd-run --scope` still belongs to the caller, and on November 7 near 18:14 UTC lap 12 died with the session
that launched it.

Each run has a registry entry `.local/dispatch/<name>.json`, its output `<cwd>/<name>.out`, and on exit `.local/dispatch/<name>.exit`
(`<code> <UTC time>`). A run that is gone with no exit file was killed.

  runs.py start NAME SCRIPT --seconds S --surface card|cores|both [--cores N | --arms K] [--memory M] [--log FILE] [--progress REGEX] [--gate]
                                                               launch `bash SCRIPT` in its own directory as a service
  runs.py adopt NAME UNIT --out FILE [--log FILE]              register a service already running
  runs.py status [NAME ...]                                    one line a run: state, elapsed, last progress line
  runs.py stop NAME                                            stop a run (its service)
  runs.py watch [NAME ...] [--every SECONDS]                   events for a Monitor: ends, kills, failure lines, and
                                                               a heartbeat with the UTC time every SECONDS (1800)

A local run is sized before it starts (Brandon, December 13: no exploratory run over five minutes on the cores alone). `start`
refuses `--surface cores` over 300 seconds, gives the arm every core no running arm holds, or its share of them where `--arms K`
arms start together (`taskset`: the crew pins its threads within them, so two arms never share cores), caps its memory at M,
prints its expected end in Pacific time, and stops it at twice its seconds (exit 124). Past its memory cap the sampler stops it
(SIGTERM, a RUN_STOPPED line) while the kernel holds it back (MemoryHigh); the kernel kills it only well past the cap, for KDE's
oom_notifier tells Brandon of every kernel kill in a cgroup as the system short of memory (December 15).

A run's surface is measured, not declared (the revised plan, December 13 evening): beside it `runs.py sample NAME` reads each
second the run's share of the card (`nvidia-smi pmon`, its processes' streaming multiprocessors) and its threads' load (all its
threads in cores, and its busiest thread), and writes their means into the run's entry; `status` shows them. Past 300 seconds a
run whose share of the card is under half is stopped, and says so: a RUN_STOPPED line with the reason in its output and its log,
and an exit file (143). A `--gate` run (the bounded medium's gate, which streams a gigabyte) is asked only past 1,800 seconds, and
is stopped there whatever its share (Brandon, December 15).

`watch` exits once every run it watches has ended. Under the Monitor tool, its 30-minute expiry also wakes the agent,
so a waiting agent always gets the time and every run's state at least every half hour (Brandon, November 7 18:23).
"""
import argparse, fcntl, json, os, re, subprocess, sys, time
from datetime import datetime, timezone
from pathlib import Path
from zoneinfo import ZoneInfo

def _main_checkout():
    # One registry for the machine: the main checkout's `.local/runs`, whichever worktree the tool runs from.
    here = Path(__file__).resolve().parent.parent
    r = subprocess.run(["git", "-C", str(here), "rev-parse", "--path-format=absolute", "--git-common-dir"], capture_output=True, text=True)
    return Path(r.stdout.strip()).parent if r.returncode == 0 and r.stdout.strip() else here


REG = _main_checkout() / ".local" / "dispatch"
FAILURE = re.compile(r"error|panic|Killed|refused|Traceback|LOCK_BUSY|RUN_STOPPED", re.I)
# [November 11 22:58] A count that reads zero reports no failure: every FIELD_LAP line prints next_refused=0, and the watch
# flagged each lap line of the P8 laps as a failure. A count above zero still reads as one.
ZERO_COUNT = re.compile(r"\b\w+=0+(?:\.0+)?(?![\w.])")


def failure(text):
    """Whether a log line reports a failure: a failure word outside the counts that read zero."""
    return FAILURE.search(ZERO_COUNT.sub("", text)) is not None
DEFAULT_PROGRESS = r"^FIELD_\w+ lap="
CORES_ALONE = 300  # seconds a run on the cores alone may take (Brandon, December 13)
UNITS = {"K": 1 << 10, "M": 1 << 20, "G": 1 << 30, "T": 1 << 40}


def bytes_of(size):
    """A size as systemd reads it (12G, 800M, or bytes)."""
    size = size.strip().upper()
    return int(float(size[:-1]) * UNITS[size[-1]]) if size and size[-1] in UNITS else int(size)
GATE = 1800        # seconds a gate run of the bounded medium may take before the card's share is asked (Brandon, December 15)
PACIFIC = ZoneInfo("America/Los_Angeles")


def pacific(t):
    return datetime.fromtimestamp(t, PACIFIC).strftime("%H:%M %Z")


def held_cpus():
    """One snapshot. Asking systemd separately about every historical
    unit can take longer than the interval between two launches."""
    rows = json.loads(subprocess.check_output(["systemctl", "--user", "list-units", "--all", "--no-pager",
                      "--state=active,activating,deactivating,reloading", "--output=json"]))
    live = {r["unit"].removesuffix(".service") for r in rows}
    held = set()
    for p in REG.glob("*.json"):
        e = json.loads(p.read_text())
        if e.get("cpus") and e["backend"] == "local" and e["unit"].removesuffix(".service") in live:
            held.update(e["cpus"])
    return held


def free_cpus(n, held, every):
    """The first n cores no running arm holds, in order, or None."""
    free = [c for c in every if c not in held]
    return free[:n] if len(free) >= n else None


def utc(t=None):
    return datetime.fromtimestamp(t or time.time(), timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def entry(name):
    p = REG / f"{name}.json"
    if not p.exists():
        sys.exit(f"no run named {name}")
    return json.loads(p.read_text())


def save(e):
    REG.mkdir(parents=True, exist_ok=True)
    # A second launcher can be reading the sampler's latest figures.
    target = REG / f"{e['name']}.json"
    temp = target.with_suffix(f".{os.getpid()}.tmp")
    temp.write_text(json.dumps(e, indent=1) + "\n")
    temp.replace(target)


def unit_active(unit):  # an entry from the Colab days has no unit
    r = unit and subprocess.run(["systemctl", "--user", "is-active", unit], capture_output=True, text=True)
    return bool(r) and r.stdout.strip() in ("active", "activating", "deactivating")


def tail_match(path, pattern, lines=4000):
    try:
        with open(path, "rb") as f:
            f.seek(0, 2)
            f.seek(max(0, f.tell() - (1 << 20)))
            text = f.read().decode(errors="replace").splitlines()[-lines:]
    except OSError:
        return None
    rx = re.compile(pattern)
    for line in reversed(text):
        if rx.search(line):
            return line
    return None


def state(e):
    """(state, exit text, last progress line, failure lines)."""
    xf = REG / f"{e['name']}.exit"
    ext = xf.read_text().strip() if xf.exists() else "-"
    if e.get("adopted") and ext == "-" and not unit_active(e.get("unit")):
        m = tail_match(e["out"], r"^MAIN exit|^RUN_EXIT")
        ext = m or "-"
    st = "running" if unit_active(e.get("unit")) else ("exited" if ext != "-" else "gone")
    fails = []
    try:
        with open(e["log"], errors="replace") as f:
            fails = [l.rstrip()[:200] for l in f if failure(l) and not l.startswith(("FIELD_COMMAND", "#"))][-3:]
    except OSError:
        pass
    return (st, ext, tail_match(e["log"], e["progress"]), fails)


def line(e, st):
    s, ext, prog, _ = st
    end = time.time()
    if ext != "-":
        try:
            end = datetime.strptime(ext.split()[1], "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp()
        except ValueError:
            pass
    el = int(end - e["started_epoch"])
    p = (prog or "-").strip()
    m = re.findall(r"\b(?:n|sections|ms)=[\d/]+", p)
    short = " ".join(m) if m else p[:120]
    due = f" of {e['seconds'] // 60}m{e['seconds'] % 60:02d}s ({e['surface']})" if e.get("seconds") else ""
    m = e.get("measured")
    meas = f" card {m['card']}% cores {m['cores']} busiest thread {m['busiest']}%{' STOPPED: ' + m['stopped'] if m.get('stopped') else ''}" if m else ""
    return f"{e['name']} [{e['backend']}] {s}{'' if ext == '-' else ' (' + ext + ')'} elapsed {el // 3600}h{el % 3600 // 60:02d}m{due}{meas}  {short}"


def cmd_start(a):
    if a.gate and a.seconds > GATE:
        sys.exit(f"refused: a gate run of {a.seconds} s; a gate run may take {GATE} s")
    if a.surface == "cores" and a.seconds > CORES_ALONE and not a.gate:
        sys.exit(f"refused: {a.seconds} s on the cores alone; over {CORES_ALONE} s a run is made fast or put on the card first")
    # Reserve cores and publish the reservation under the same lock.
    # A busy start exits 75 before creating a unit or an exit file.
    REG.mkdir(parents=True, exist_ok=True)
    with (REG / "start.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        start_locked(a)


def start_locked(a):
    every, held = sorted(os.sched_getaffinity(0)), held_cpus()
    if a.cores is not None and not 1 <= a.cores <= len(every):
        sys.exit(f"refused: requested {a.cores} cores of {len(every)}")
    cpus = free_cpus(a.cores or max(1, len(every) // a.arms), held, every) or (None if a.cores else [c for c in every if c not in held] or None)
    if cpus is None:
        print(f"busy: need {a.cores or 1} free cores before starting {a.name}", file=sys.stderr)
        sys.exit(os.EX_TEMPFAIL)
    script = Path(a.script).resolve()
    cwd = script.parent
    out = cwd / f"{a.name}.out"
    unit = f"holonics-run-{a.name}"
    if unit_active(unit):
        sys.exit(f"{unit} is already running")
    xf = REG / f"{a.name}.exit"
    REG.mkdir(parents=True, exist_ok=True)
    xf.unlink(missing_ok=True)
    cpu_list = ",".join(map(str, cpus))
    wrapper = (f'taskset -c {cpu_list} timeout --kill-after=30 {2 * a.seconds} bash {script}; c=$?; '
               f'echo "$c $(date -u +%FT%TZ)" > {xf}; echo "RUN_EXIT $c $(date -u +%FT%TZ)"')
    cap = bytes_of(a.memory) # the sampler stops a run that passes it; the kernel holds it back there (MemoryHigh) and kills it
    backstop = cap + max(cap >> 1, 1 << 31) # only well past it, for every kernel kill in a cgroup KDE's oom_notifier announces to Brandon
                                            # as the system short of memory (December 15: the runs' own caps raised them all night)
    subprocess.run(["systemd-run", "--user", "--quiet", f"--unit={unit}", "--collect", f"--working-directory={cwd}",
                    "-p", f"MemoryHigh={cap}", "-p", f"MemoryMax={backstop}", "-p", "MemorySwapMax=0",
                    "-p", f"StandardOutput=append:{out}", "-p", f"StandardError=append:{out}", "bash", "-c", wrapper], check=True)
    now = time.time()
    save({"name": a.name, "backend": "local", "unit": unit, "script": str(script), "cwd": str(cwd), "out": str(out),
          "log": str(Path(a.log).resolve()) if a.log else str(out), "progress": a.progress, "started": utc(now), "started_epoch": now,
          "seconds": a.seconds, "surface": a.surface, "cpus": cpus, "memory": a.memory, "gate": a.gate})
    subprocess.run(["systemd-run", "--user", "--quiet", f"--unit=holonics-sample-{a.name}", "--collect", sys.executable, str(Path(__file__).resolve()),
                    "sample", a.name], check=True)
    print(f"started {unit} on {a.surface}, cores {cpu_list}, memory {a.memory}; expected end {pacific(now + a.seconds)}, "
          f"stopped at {pacific(now + 2 * a.seconds)}; output {out}")


def card_share(pids):
    """The run's processes' share of the card's streaming multiprocessors, in percent, over one second."""
    r = subprocess.run(["nvidia-smi", "pmon", "-c", "1", "-s", "u"], capture_output=True, text=True)
    share = 0
    for row in r.stdout.splitlines():
        f = row.split()
        if len(f) > 3 and not row.startswith("#") and f[1].isdigit() and int(f[1]) in pids and f[3].isdigit():
            share += int(f[3])
    return share


def ticks(pids):
    """Each of the run's threads' time on the cores so far, in clock ticks."""
    t = {}
    for p in pids:
        for task in Path(f"/proc/{p}/task").glob("*"):
            try:
                f = (task / "stat").read_text().rsplit(")", 1)[1].split()
                t[task.name] = int(f[11]) + int(f[12])
            except (OSError, IndexError):
                pass
    return t


def stopped(e, why):
    """A run stopped by the sampler says so where it is read (December 14: the whole rung was stopped with an empty output): a
    RUN_STOPPED line in its output and its log, and an exit file, so `status` and `watch` show the stop and its reason."""
    text = f"RUN_STOPPED {why} {utc()}\n"
    for path in dict.fromkeys([e["out"], e.get("log") or e["out"]]):
        try:
            with open(path, "a") as f:
                f.write(text)
        except OSError:
            pass
    (REG / f"{e['name']}.exit").write_text(f"143 {utc()} stopped: {why}\n")


def cmd_sample(a):
    e = entry(a.name)
    cg = subprocess.run(["systemctl", "--user", "show", e["unit"], "-p", "ControlGroup", "--value"], capture_output=True, text=True).stdout.strip()
    hz, sums, n, last, t_last = os.sysconf("SC_CLK_TCK"), [0, 0.0, 0.0], 0, {}, time.time()
    while unit_active(e["unit"]):
        try:
            pids = {int(x) for x in Path(f"/sys/fs/cgroup{cg}/cgroup.procs").read_text().split()}
        except OSError:
            break
        time.sleep(max(0.0, 1 - (time.time() - t_last)))
        card, now, t = card_share(pids), time.time(), ticks(pids)
        busy = [(t[k] - last.get(k, t[k])) / hz / (now - t_last) for k in t]
        last, t_last = t, now
        sums, n = [sums[0] + card, sums[1] + sum(busy), sums[2] + max(busy, default=0.0)], n + 1
        e = entry(a.name)
        e["measured"] = {"card": round(sums[0] / n), "cores": round(sums[1] / n, 1), "busiest": round(100 * sums[2] / n), "seconds": n}
        allowed = GATE if e.get("gate") else CORES_ALONE
        try:
            held = int(Path(f"/sys/fs/cgroup{cg}/memory.current").read_text())
        except (OSError, ValueError):
            held = 0
        e["measured"]["memory_most"] = max(entry(a.name).get("measured", {}).get("memory_most", 0), held >> 20)
        if e.get("memory") and held > bytes_of(e["memory"]):
            e["measured"]["stopped"] = f"its memory {held >> 20} MB past its cap {e['memory']}"
        elif (now - e["started_epoch"] > allowed and e["measured"]["card"] * 2 < 100) or (e.get("gate") and now - e["started_epoch"] > GATE):
            e["measured"]["stopped"] = (f"the card's share {e['measured']['card']}% under half past {allowed} s" if e["measured"]["card"] * 2 < 100
                                        else f"a gate run past its {GATE} s")
        if e["measured"].get("stopped"):
            save(e)
            stopped(e, e["measured"]["stopped"])
            subprocess.run(["systemctl", "--user", "stop", e["unit"]])
            break
        save(e)


def cmd_adopt(a):
    if not unit_active(a.unit):
        sys.exit(f"{a.unit} is not running")
    r = subprocess.run(["systemctl", "--user", "show", a.unit, "-p", "ActiveEnterTimestamp", "--value", "--timestamp=unix"], capture_output=True, text=True)
    t = float(r.stdout.strip().lstrip("@") or time.time())
    out = str(Path(a.out).resolve())
    save({"name": a.name, "backend": "local", "unit": a.unit, "adopted": True, "out": out, "log": str(Path(a.log).resolve()) if a.log else out,
          "progress": a.progress, "started": utc(t), "started_epoch": t})
    print(f"adopted {a.unit} (since {utc(t)})")


def cmd_status(a):
    names = a.names or sorted(p.stem for p in REG.glob("*.json"))
    for n in names:
        e = entry(n)
        print(line(e, state(e)))


def cmd_stop(a):
    e = entry(a.name)
    subprocess.run(["systemctl", "--user", "stop", e["unit"]])
    print(f"stopped {e['unit']}")


def cmd_watch(a):
    names = a.names or [p.stem for p in REG.glob("*.json") if state(json.loads(p.read_text()))[0] == "running"]
    if not names:
        print(f"{utc()} no run is running")
        return
    entries = {n: entry(n) for n in names}
    last_state: dict = {n: None for n in names}
    seen_fail = {n: set() for n in names}
    beat = 0.0
    poll = 20
    while True:
        now = time.time()
        live = 0
        sts = {}
        for n, e in entries.items():
            st = sts[n] = state(e)
            if st[0] != last_state[n] and last_state[n] is not None or st[0] in ("exited", "gone") and last_state[n] is None:
                print(f"{utc()} {line(e, st)}", flush=True)
            last_state[n] = st[0]
            for f in st[3]:
                if f not in seen_fail[n]:
                    seen_fail[n].add(f)
                    print(f"{utc()} {n} FAILURE LINE: {f}", flush=True)
            live += st[0] in ("running", "unreachable")
        if now - beat >= a.every:
            beat = now
            print(f"{utc()} heartbeat: " + "; ".join(line(entries[n], sts[n]) for n in names), flush=True)
        if not live:
            print(f"{utc()} every watched run has ended", flush=True)
            return
        time.sleep(poll)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("start"); s.add_argument("name"); s.add_argument("script"); s.add_argument("--log"); s.add_argument("--progress", default=DEFAULT_PROGRESS)
    s.add_argument("--seconds", type=int, required=True); s.add_argument("--surface", choices=("card", "cores", "both"), required=True)
    s.add_argument("--cores", type=int); s.add_argument("--arms", type=int, default=1); s.add_argument("--memory", default="18G")
    s.add_argument("--gate", action="store_true")  # the bounded medium's gate run: GATE seconds before the card's share is asked
    s = sub.add_parser("adopt"); s.add_argument("name"); s.add_argument("unit"); s.add_argument("--out", required=True); s.add_argument("--log"); s.add_argument("--progress", default=DEFAULT_PROGRESS)
    s = sub.add_parser("status"); s.add_argument("names", nargs="*")
    s = sub.add_parser("stop"); s.add_argument("name")
    s = sub.add_parser("sample"); s.add_argument("name")
    s = sub.add_parser("watch"); s.add_argument("names", nargs="*"); s.add_argument("--every", type=int, default=1800)
    a = ap.parse_args()
    {"start": cmd_start, "adopt": cmd_adopt, "status": cmd_status, "stop": cmd_stop, "watch": cmd_watch, "sample": cmd_sample}[a.cmd](a)


if __name__ == "__main__":
    main()
