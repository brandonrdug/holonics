"""Hear an already screened four-stage curriculum, in resumable sittings.

    python3 tools/athena_course.py ROOT DIR recurrent JUDGE [--through 8]
    python3 tools/athena_course.py ROOT OTHER retention JUDGE

Run make and make card first. ROOT is the output of athena_curriculum.
Use a private DIR per arm. Both arms can also start with a copy of the
common first state in DIR/live. The foreground driver waits for one
registered job at a time. Stopping it leaves the current job to finish.
Repeat the command to continue. A failed or incomplete reading blocks
the next lesson. A new report is published only once complete. A busy
machine delays the launch. Only a refusal before the worker starts can
be retried without checking the course position again.
"""
import argparse
import fcntl
import json
import os
from pathlib import Path
import shlex
import shutil
import signal
import subprocess
import sys
import time

from athena_checkpoint import checkpoint, history
from athena_curriculum import MIB, STAGES, digest, parts, settings
import runs


PROJECT = Path(__file__).resolve().parent.parent
SIZE = parts()
READS = (*STAGES[:-1], 2048*MIB, STAGES[-1])  # the study stages, and 2 GiB between the last two
STOPS = [i for i in range(len(SIZE)) if sum(SIZE[:i+1]) in READS]


def inputs(root, arm, i):
    part = root/arm/f"{i:02d}.bin"
    m = json.loads(part.with_suffix(".json").read_text())
    if (m["part"] != i or m["bytes"] != SIZE[i] or part.stat().st_size != SIZE[i] or
            m["panel"] != digest(root/"panel.tsv")):
        raise ValueError(f"wrong curriculum part {i}")
    return part,m["sha256"]


def position(root, dest, arm):
    live = dest/"live"
    if not (live/"state").exists():
        if (live/"heard.tsv").exists():
            raise ValueError("missing state")
        return 0
    rows = history(live)
    for i,row in enumerate(rows):
        part,sha = inputs(root,arm,i)
        # Part zero is common to the two arms. Never change arm later.
        if (row["sha256"] != sha or row["segment"] != "0" or row["from"] != "0" or
                int(row["to"]) != SIZE[i] or int(row["octets"]) != SIZE[i] or
                (i and Path(row["file"]).resolve() != part.resolve())):
            raise ValueError(f"wrong prefix at part {i}")
    return len(rows)


def teach(binary, live, part, log):
    """Record device residency of the learner, excluding the desktop."""
    start = time.monotonic()
    peak = 0
    with log.open("x") as out:
        print("elapsed_s\tdevice_mib",file=out,flush=True)
        with subprocess.Popen([binary,"next",live,part,"card"]) as p:
            def forward(sig, _frame):
                p.send_signal(sig)
            prior = signal.signal(signal.SIGTERM,forward)
            try:
                while p.poll() is None:
                    try:
                        p.wait(timeout=2)
                        break
                    except subprocess.TimeoutExpired:
                        pass
                    try:
                        rows = subprocess.check_output(["nvidia-smi","--query-compute-apps=pid,used_gpu_memory",
                                                        "--format=csv,noheader,nounits"],text=True,timeout=4)
                    except (OSError,subprocess.SubprocessError):
                        continue
                    used = sum(int(m) for pid,m in (v.split(",") for v in rows.splitlines() if v.count(",")==1)
                               if pid.strip()==str(p.pid) and m.strip().isdecimal())
                    if used:
                        print(round(time.monotonic()-start),used,sep="\t",file=out,flush=True)
                        peak = max(peak,used)
            finally:
                signal.signal(signal.SIGTERM,prior)
            if p.returncode:
                raise RuntimeError(f"hearing exited {p.returncode}")
    print("sampled peak MiB",peak or "unknown",flush=True)


def work(root, dest, arm, judge, kind, i, name):
    os.chdir(dest)
    binary, live = dest/"build/athena", dest/"live"
    n = position(root,dest,arm)
    if kind == "hear":
        if i != n:
            raise ValueError("another hearing changed the state")
        part,sha = inputs(root,arm,i)
        if digest(part) != sha:
            raise ValueError("lesson differs from its manifest")
        if not (live/"state").exists():
            subprocess.run([binary,"new",live,"card"],check=True)
        teach(binary,live,part,dest/"jobs"/f"{name}.tsv")
        if position(root,dest,arm) != i+1:
            raise ValueError("hearing did not commit")
    else:
        snap, report = dest/f"c{i:02d}",dest/f"p{i:02d}"
        if not snap.exists():
            if n != i+1:
                raise ValueError(f"missing historical checkpoint {i}")
            temp = dest/"jobs"/f"{name}.state"
            subprocess.run(["cp","-a","--reflink=auto",live,temp],check=True)
            temp.rename(snap)
        if history(snap) != history(live)[:i+1]:
            raise ValueError("checkpoint and live history diverge")
        if report.exists():
            raise ValueError("refusing to replace an earlier report")
        temp = dest/"jobs"/f"{name}.report"
        paths = settings(root)
        checkpoint(root,snap,temp,paths["written"],paths["six"]/"folds/4-held",judge,binary)
        with (temp/"status.txt").open("x") as out:
            subprocess.run([binary,"status",snap,"card"],check=True,stdout=out)
        temp.rename(report)
        print("Complete report",report,flush=True)
    print("COMPLETE",kind,i,flush=True)


def dispatch(root,dest,arm,judge,kind,i):
    while not attempt(root,dest,arm,judge,kind,i):
        print(f"Waiting for resources before {kind} {i}",flush=True)
        time.sleep(60)


def attempt(root,dest,arm,judge,kind,i):
    name = f"athena-{arm}-{i:02d}-{kind}-{time.time_ns()}"
    job = dest/"jobs"/(name+".sh")
    busy = job.with_suffix(".busy")
    cmd = [sys.executable,str(Path(__file__).resolve()),"--worker",str(root),str(dest),arm,str(judge),kind,str(i),name]
    with job.open("x") as f:
        print("set -eu",file=f)
        for fd,resource in ((9,"gpu"),(8,"host")):
            print(f"exec {fd}>"+shlex.quote(str(runs.REG.parent/(resource+".lock"))),file=f)
            print(f"flock -n -E 75 {fd} || {{ r=$?; if [ \"$r\" = 75 ]; then : > {shlex.quote(str(busy))}; fi; exit \"$r\"; }}",file=f)
        print("exec",shlex.join(cmd),file=f)
    launch = subprocess.run([sys.executable,runs.__file__,"start",name,job,"--surface","both","--memory","20G",
                             "--gate","--seconds","1200","--progress","^athena:|^screen clear|^names|^COMPLETE"])
    if launch.returncode == os.EX_TEMPFAIL:
        return False
    launch.check_returncode()
    exitfile = runs.REG/(name+".exit")
    while not exitfile.is_file() or not exitfile.stat().st_size:
        time.sleep(2)
        if not runs.unit_active("holonics-run-"+name) and not exitfile.exists():
            raise RuntimeError(f"{name} ended without a receipt")
    code = exitfile.read_text().split()[0]
    if code == "75" and busy.is_file():
        return False
    if code != "0":
        raise RuntimeError(f"{name} did not finish. See {job.with_suffix('.out')}")
    print(name,"finished",flush=True)
    return True


def course(root,dest,arm,judge,last):
    dest.mkdir(mode=0o700,parents=True,exist_ok=True)
    with (dest/"course.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        jobs = dest/"jobs"
        jobs.mkdir(exist_ok=True,mode=0o700)
        target = dest/"build"
        if not target.exists():
            temp = jobs/f"build-{time.time_ns()}"
            shutil.copytree(PROJECT/"build/card",temp/"card")
            shutil.copy2(PROJECT/"build/athena",temp/"athena")
            temp.rename(target)
        spec = dict(root=str(root),arm=arm,judge=str(judge),panel=digest(root/"panel.tsv"),judge_sha=digest(judge),
                    build={str(p.relative_to(target)):digest(p) for p in target.rglob("*") if p.is_file()})
        note = dest/"course.json"
        if not note.exists():
            with note.open("x") as f:
                json.dump(spec,f,sort_keys=True,indent=2)
        if json.loads(note.read_text()) != spec:
            raise ValueError("course, judge or executable changed")
        n = position(root,dest,arm)
        for i in range(last+1):
            if i >= n:
                dispatch(root,dest,arm,judge,"hear",i)
            if i in STOPS:
                report = dest/f"p{i:02d}"
                if not report.exists():
                    dispatch(root,dest,arm,judge,"read",i)
                for filename in ("ask.tsv","ask.err","read.txt","language.tsv","gauge.txt","full.tsv","origins.tsv","writes.txt","selection.tsv",
                                 "drawn.pgm","checksums.tsv","status.txt"):
                    if not (report/filename).stat().st_size:
                        raise ValueError(f"incomplete report {i} {filename}")
                print((report/"read.txt").read_text(),flush=True)
                print("Read the complete writes in",report/"writes.txt",flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        _,_,root,dest,arm,judge,kind,index,name = sys.argv
        work(Path(root),Path(dest),arm,Path(judge),kind,int(index),name)
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("root",type=Path)
        parser.add_argument("dest",type=Path)
        parser.add_argument("arm",choices=["recurrent","retention"])
        parser.add_argument("judge",type=Path)
        parser.add_argument("--through",type=int,choices=STOPS,default=STOPS[-1])
        args = parser.parse_args()
        course(args.root.resolve(),args.dest.resolve(),args.arm,args.judge.resolve(),args.through)
