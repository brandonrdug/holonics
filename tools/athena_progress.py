"""Compare checkpoint reports on identical prompts and identical byte positions.

    python3 tools/athena_progress.py DIR/p00 DIR/p02 DIR/p08 DIR/p32

The exclusion screen protects aligned reference windows. The provenance
receipt separately finds *all* literal text windows of that width, including
unaligned ones. Remove the union of the marked positions across every
report before comparing prices. A stricter line discards affected passages
in their entirety. The price at a remaining position still conditions on
the true prefix. Neither filter identifies paraphrases. The value columns
follow the input order. Improved and worse compare first with last. Exact
rows use the panel's token boundary rule. Costs are millibits per byte,
computed with the hearing gauge's 33-bit charge for zero flow.
"""
from collections import defaultdict
import csv
from pathlib import Path
import sys

from athena_screen import LONG
import logic_panel as lp
import reads


def measured(folder):
    with (folder/"ask.tsv").open("rb") as f:
        rows = [line.rstrip(b"\n").split(b"\t") for line in f]
    panel, exact, prices = {}, set(), {}
    for key, prompt, written, ref in rows:
        label = key.decode("ascii")
        if label in panel:
            raise ValueError("repeated question")
        panel[label] = (prompt,ref)
        if lp.ends_there(lp.unescaped(written.decode("utf8","replace")),lp.unescaped(ref.decode("utf8","replace"))):
            exact.add(label)
    with (folder/"ask.err").open(encoding="utf8",errors="replace") as f:
        for line in f:
            if not line.startswith("gauge flows="):
                continue
            label, *flows = line.split("=",1)[1].split()
            if label in prices or not flows:
                raise ValueError("bad reference receipt")
            # The existing hearing gauge charges 33 bits on zero.
            prices[label] = [hearing_price(int(v)) for v in flows]
    with (folder/"full.tsv").open() as f:
        declared = {}
        for row in csv.DictReader(f,delimiter="\t"):
            if row["side"] == "reference":
                if row["row"] in declared:
                    raise ValueError("duplicate reference")
                declared[row["row"]] = (int(row["bytes"]),int(row["text_overlap"]))
    expected = {k for k,(_,ref) in panel.items() if k.partition(":")[0] in LONG and ref.strip(b".")}
    if not expected or prices.keys()!=expected or declared.keys()!=expected:
        raise ValueError("incomplete prices")
    covered = {k:set() for k in prices}
    with (folder/"origins.tsv").open() as f:
        for row in csv.DictReader(f,delimiter="\t"):
            if row["side"] != "reference":
                continue
            k, start, length = row["row"],int(row["offset"]),int(row["length"])
            if k not in declared or start<0 or length<=0 or start+length>len(prices[k]):
                raise ValueError("invalid reference interval")
            covered[k].update(range(start,start+length))
    if any((len(prices[k]),len(covered[k]))!=declared[k] for k in expected):
        raise ValueError("reference receipt disagrees with provenance")
    return panel,exact,prices,covered


def hearing_price(flow):
    if not 0 <= flow <= 1<<32:
        raise ValueError("invalid hearing flow")
    return (32<<reads.FRACTION)-reads.lg(flow) if flow else 33<<reads.FRACTION


def matched(records):
    if len(records)<2 or any(r[0]!=records[0][0] for r in records[1:]):
        raise ValueError("two or more reports of the same panel required")
    panel = records[0][0]
    groups = defaultdict(list)
    for k in panel:
        groups[k.partition(":")[0]].append(k)
    yield ["measure","kind","rows","bytes",*(f"value_{i}" for i in range(len(records))),"improved","worse"]
    for kind,keys in groups.items():
        counts = [sum(k in correct for k in keys) for _,correct,_,_ in records]
        first,last = records[0][1],records[-1][1]
        yield ["exact",kind,len(keys),"-",*counts,len((last-first).intersection(keys)),len((first-last).intersection(keys))]
    prices = [r[2] for r in records]
    covered = {k:set().union(*(r[3][k] for r in records)) for k in prices[0]}
    for kind,keys in [("all",list(prices[0]))]+[(g,keys) for g,keys in groups.items() if g in LONG]:
        for measure in ("all","unmarked","whole"):
            totals = [0]*len(records)
            rows = better = worse = n = 0
            for k in keys:
                if k not in covered or (measure=="whole" and covered[k]):
                    continue
                pos = [j for j in range(len(prices[0][k])) if measure!="unmarked" or j not in covered[k]]
                if not pos:
                    continue
                cost = [sum(p[k][j] for j in pos) for p in prices]
                rows += 1
                n += len(pos)
                better += cost[-1]<cost[0]
                worse += cost[-1]>cost[0]
                for i,c in enumerate(cost):
                    totals[i] += c
            yield [measure+"-mb",kind,rows,n,*[v*1000//(n<<reads.FRACTION) if n else "-" for v in totals],better,worse]


if __name__ == "__main__":
    if len(sys.argv)<3:
        raise SystemExit(__doc__)
    for line in matched([measured(Path(p)) for p in sys.argv[1:]]):
        print(*line,sep="\t")
