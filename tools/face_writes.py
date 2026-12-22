"""Read independent free continuations. Show agreement with the archived
writer and, separately, movement relative to the fresh writer. Supply the
first training part, the original report folder and each face_read output
(long and short sets can be supplied separately). No cleaned output is
used to test a boundary or to classify a block.
"""

import sys
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path

import athena_progress as ap
from athena_trace import intervals
from face_report import require
import logic_panel as lp

ARMS = ("issued", "retain", "release", "reset", "path", "time-path", "both")


def read(panel, paths):
    writes = defaultdict(dict)
    stats = defaultdict(Counter)
    for path in paths:
        with path.open("rt") as f:
            for line in f:
                label, arm, text, *counts = line.rstrip("\n").split("\t")
                require(label in panel and arm in ARMS and label not in writes[arm], "unexpected trial")
                b = bytes.fromhex(text)
                n = len(panel[label][1])
                require(len(b) == n+n//2+8, "changed horizon")
                cases, active, changed, exhausted = map(int, counts)
                require(0 <= cases <= active <= len(b) and 0 <= changed <= len(b)
                        and 0 <= exhausted <= len(b), "bad visit counts")
                writes[arm][label] = b
                stats[arm].update(bytes=len(b), admissions=cases, active=active,
                                  changed=changed, fallback=exhausted)
    require(set(writes)==set(ARMS) and all(writes[k].keys()==writes["issued"].keys() for k in ARMS),
            "incomplete comparison")
    return writes, stats


def displayed(b):
    return (b.replace(b"\n",b"\\n").replace(b"\t",b"\\t").translate(
        bytes.maketrans(b"\x00\x01",b"\x02\x03")).replace(b"\x02",b"\\0").replace(b"\x03",b"\\1"))


def archive(report):
    with (report/"ask.tsv").open("rb") as f:
        return {row[0].decode("ascii"):row[2] for row in (r.rstrip(b"\n").split(b"\t") for r in f)}


def emit(*args):
    print(*args, sep="\t")


def measure(first, panel, answers):
    # Exactly the source reader and thirds of athena_progress.continuity.
    kinds, classify = ap.source_reader(intervals([first]))
    emit("reading","rows","thirds","all_three","jumps","parsed","code_lines","nearer","taken",
         "dialogue","again_pm","distinct_pm","bytes","spaces","controls_0_7","longest_run")
    for arm,writes in answers.items():
        rows = thirds = intact = jumps = 0
        total = spaces = controls = longest = 0
        tokens = Counter()
        parsed = lines = 0
        for k,b in writes.items():
            group = k.partition(":")[0]
            n = len(panel[k][1])
            if group in kinds:
                require(n>=9 and len(b)>=n, "incomplete thirds")
                c = [classify(b[j*n//3:(j+1)*n//3]) for j in range(3)]
                rows += 1
                thirds += c.count(group)
                intact += c.count(group)==3
                jumps += sum(x is None or x!=y for x,y in zip(c,c[1:]))
            if group == "code":
                a,d = ap.python_lines(b)
                parsed += a
                lines += d
            # Text counts on the common reference length. Byte failures
            # and the longest constant run use the entire continuation.
            if group!="prose":
                tokens.update(lp.counts(b[:n]))
            if arm=="reference" and group=="prose":
                continue  # the four prompts use dots as length markers
            total += len(b)
            spaces += b.count(b" ")
            controls += sum(x<8 for x in b)
            longest = max(longest, max((sum(1 for _ in run) for x,run in groupby(b)),default=0))
        n, own, taken = ap.pairing(panel,writes)
        emit(arm,rows,thirds,intact,jumps,parsed,lines,own,taken,n,
             *(tokens[k]*1000//max(1,tokens["tokens"]) for k in ("again","distinct")),
             total,spaces,controls,longest)


def short(panel,writes,labels):
    def text(b):
        return b.decode("utf-8","replace")
    emit("kind","n",*ARMS)
    for group in sorted(set(k.partition(":")[0] for k in labels)):
        rows = [k for k in panel if k in labels and k.partition(":")[0]==group]
        emit(group,len(rows),*(sum(lp.ends_there(text(writes[a][k]),text(panel[k][1]))
                                   for k in rows) for a in ARMS))
        if group=="open":
            def closed(a,k):
                q,y = panel[k]
                return lp.marks(lp.left_open(text(q)),text(writes[a][k])[:len(text(y))])=="closed"
            emit("closed",len(rows),*(sum(closed(a,k) for k in rows) for a in ARMS))


def main(first, report, paths):
    panel,_,prior = ap.issued(report)
    shown = archive(report)
    writes, stats = read(panel,paths)
    labels = writes["issued"].keys()
    require(labels in (panel.keys(),prior.keys(),panel.keys()-prior.keys()), "partial input")
    emit("arm","bytes","admissions","active","changed","fallback","same_long","same_short",
         "long_total","short_total")
    for arm in ARMS:
        counts = stats[arm]
        values = writes[arm]
        emit(arm,*(counts[k] for k in ("bytes","admissions","active","changed","fallback")),
             sum(values[k]==prior[k] for k in labels & prior.keys()),
             sum(displayed(values[k])==shown[k] for k in labels-prior.keys()),
             len(labels & prior.keys()),len(labels-prior.keys()))
    if labels & prior.keys():
        def restrict(a):
            return {k:a[k] for k in prior}
        answers = {"reference":{k:panel[k][1] for k in prior},"archive":prior}
        answers.update({a:restrict(writes[a]) for a in ARMS})
        measure(first,panel,answers)
    if labels-prior.keys():
        short(panel,writes,labels-prior.keys())


if __name__ == "__main__":
    if len(sys.argv) < 4:
        raise SystemExit(__doc__)
    main(Path(sys.argv[1]),Path(sys.argv[2]),list(map(Path,sys.argv[3:])))
