"""Compare checkpoint reports on identical prompts and identical byte positions.

    python3 tools/athena_progress.py DIR/p00 DIR/p02 DIR/p08 DIR/p32
    python3 tools/athena_progress.py contrast PAIRED EXCHANGED RANGES.tsv
    python3 tools/athena_progress.py cycles PAIRED EXCHANGED CUTS.tsv
    python3 tools/athena_progress.py continuity FIRST.bin REPORT [REPORT ...]
    python3 tools/athena_progress.py repeats REPORT [REPORT ...]
    python3 tools/athena_progress.py replies GROUP RANGES.tsv REPORT [REPORT ...]
    python3 tools/athena_progress.py coherence FIRST.bin REPORT [REPORT ...]

The exclusion screen protects aligned reference windows. The provenance
receipt separately finds *all* literal text windows of that width, including
unaligned ones. Remove the union of the marked positions across every
report before comparing prices. A stricter line discards affected passages
in their entirety. The price at a remaining position still conditions on
the true prefix. Neither filter identifies paraphrases. The value columns
follow the input order. Improved and worse compare first with last. Exact
rows use the panel's token boundary rule. Costs are millibits per byte,
computed with the hearing gauge's 33-bit charge for zero flow.

Contrast takes two ask directories over the same panel. Train the
first with matched prompts and responses and the second with exchanged
prompts. The range file has five tab-separated columns, without a header.
Each line gives a group, the intended row key, the alternative row key
and the two ends of a nonempty half-open interval of response bytes.
Both rows must have exactly the same response. Each group tests one
interval per question. The prices here use the writer's normalized
fallback. A positive gap means the intended prompt saved bits. The
interaction subtracts the exchanged gap before rounding.
When a prompt reappears with another target, any recorded free writes
must agree up to their common length. On identical forced prefixes the
raw offers for the same next byte must also agree.

Cycles preserves the donor permutation when a conversation leaves.
Use seven tab-separated columns without a header. Give the group,
the intended key, the one-step and two-step alternatives, the number
of leading prompt bytes donated (zero for the whole prompt), and the
two ends of the response interval. Both alternatives must be measured
on the same target. Two steps can lead back to the original key.
Every member of a cycle uses the same interval. On withdrawal, give
the predecessor the missing row's donor. An isolated survivor now
contributes zero and its bytes remain in the denominator. Price
columns are microbits per byte, rounded down only after comparison.
The range over deletions measures influence, not uncertainty.

Continuity trains a byte trigram table per source of the first lesson
using its companion .tsv. It reads each third of the free reply up to
the length of the reference, without the prompt, and counts the thirds
most cheaply described by the expected source. The reference itself is
tested too. The resulting style scores cannot establish correctness
or understanding.

Repeats reads the full free writes, including all nonprinting bytes.
Spaces count only in runs of at least eight. A double is an exact
immediate recurrence of a block of at least 24 bytes. Count leftmost
longest nonoverlapping doubles, including both halves. Some repetitions
are correct, especially in code. Thresholds here only describe output.

Replies uses the intended rows of a contrast group. In each unordered
pair the two free writes and two reference answers are compared on the
same byte interval. Ignore every word from any prompt in the group.
Compare the sum of the two set overlaps with the sum after exchanging
the answers. Words are case-folded alphabetic runs wholly inside
the interval. Two empty sets give zero overlap. The pair counts
share observations. These
are tests of vocabulary beyond the request, without a semantic judge.
The Python columns count first fences in the full free writes and
whether the enclosed code parses and defines a function. No code runs.

Coherence reads four things of each report's free writes, the reference
answers read the same way first. Code: of the nonblank lines after the
first (which continues the prompt's own line), how many lie in a run of
whole lines that parses as Python once dedented, the longest run taken
from each line, a run of bare names or constants alone not counted.
Sources: the continuity reading above, as thirds read as the prompt's
own source and jumps between successive thirds. Dialogue: rows whose
write, its words outside every dialogue prompt, is nearer its own
reference than the mean of the others, and rows taking more words from
its own prompt than from the mean of the others. Gauge: her and the
world's middle millibits a letter on the world rows (gauge.txt). These
are readings of her writes, not targets, and no code runs.
"""
import ast
from collections import Counter, defaultdict
import csv
from fractions import Fraction
from functools import cache
from itertools import combinations, groupby
from pathlib import Path
import re
import sys
import textwrap
import warnings

from athena_screen import LONG, unescape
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


def issued(folder):
    from athena_checkpoint import writing_cost
    panel, costs = {}, {}
    writes, raw = {}, {}
    with (folder/"ask.tsv").open("rb") as f:
        for row in f:
            key, q, _, y = row.rstrip(b"\n").split(b"\t")
            k = key.decode("ascii")
            if k in panel:
                raise ValueError("repeated question")
            panel[k] = unescape(q), unescape(y)
    with (folder/"ask.err").open("rb") as f:
        for row in f:
            if row.startswith(b"gauge octets="):
                k, text = row.split(b"=",1)[1].decode("ascii").split(" ",1)
                if k not in panel or k in writes:
                    raise ValueError("unexpected or repeated free write")
                writes[k] = bytes.fromhex(text)
                continue
            if not row.startswith(b"gauge choices="):
                continue
            k, *offers = row.split(b"=",1)[1].decode("ascii").split()
            if k not in panel or k in costs or len(offers) != len(panel[k][1]):
                raise ValueError("wrong writing receipt")
            costs[k], raw[k] = [], []
            for offer in offers:
                flow, arc = map(int,offer.split("/"))
                raw[k].append((flow,arc))
                costs[k].append((writing_cost(flow),writing_cost(arc)))
    if writes and not raw.keys() <= writes.keys():
        raise ValueError("missing free write")
    asked = defaultdict(list)
    for k, offers in raw.items():
        q, y = panel[k]
        for prior in asked[q]:
            if writes:
                a, b = writes[k], writes[prior]
                n = min(len(a),len(b))
                if a[:n] != b[:n]:
                    raise ValueError("free write changed with the reference")
            for u, v, x, z in zip(y,panel[prior][1],offers,raw[prior]):
                if u != v:
                    break
                if x != z:
                    raise ValueError("same prefix and next byte received different prices")
        asked[q].append(k)
    return panel, costs, writes


def writing(folder):
    panel, costs, _ = issued(folder)
    return panel, costs


def repeats(folders):
    original = None
    yield ["report","rows","bytes","spaces","max_spaces","doubled_rows",
           "nonblank_doubled_rows","doubled_bytes","max_double"]
    for folder in folders:
        panel, _, writes = issued(folder)
        if not writes:
            raise ValueError("missing free writes")
        expected = panel,{k:len(v) for k,v in writes.items()}
        if original is None:
            original = expected
        elif original != expected:
            raise ValueError("different questions or free write lengths")
        total = spaces = longest = rows = nonblank = doubled = largest = 0
        for text in writes.values():
            total += len(text)
            for run in re.finditer(rb" {8,}",text):
                spaces += len(run[0])
                longest = max(longest,len(run[0]))
            seen = marked = False
            for block in re.finditer(rb"(.{24,})\1",text,re.S):
                seen = True
                marked |= bool(block[1].strip())
                doubled += len(block[0])
                largest = max(largest,len(block[0]))
            rows += seen
            nonblank += marked
        yield [str(folder),len(writes),total,spaces,longest,rows,nonblank,doubled,largest]


def trigrams(block):
    b = memoryview(block)
    return ((x << 16) + (y << 8) + z for x,y,z in zip(b,b[1:],b[2:]))


def source_reader(parts):
    """Count inside each supplied interval. A distinct continuation
    contributes one escape, shared uniformly over the byte alphabet."""
    counts = defaultdict(Counter)
    for name, block in parts:
        name = {"libri":"transcript","wikidata":"wiki"}.get(name,name)
        if name in LONG and len(block)>=3:
            counts[name].update(trigrams(block))
    if len(counts)<2:
        raise ValueError("need at least two sources with trigrams")
    models = []
    for name, triples in counts.items():
        pairs, kinds = Counter(), Counter()
        for k, n in triples.items():
            pairs[k>>8] += n
            kinds[k>>8] += 1
        models.append((name,triples,pairs,kinds))

    @cache
    def prices(k):
        result = []
        for _, triples, pairs, kinds in models:
            n, d = pairs[k>>8], kinds[k>>8]
            result.append(reads.lg((n+d)*256)-reads.lg(triples[k]*256+d)
                          if n else 8<<reads.FRACTION)
        return result

    def read(block):
        totals = [0]*len(models)
        for k in trigrams(block):
            for i,cost in enumerate(prices(k)):
                totals[i] += cost
        least = min(totals)
        if totals.count(least)!=1:
            return None
        return models[totals.index(least)][0]
    return set(counts), read


def continuity(first, folders):
    from athena_trace import intervals
    kinds, read = source_reader(intervals([first]))
    original = None

    def score(label, panel, values):
        counts = defaultdict(lambda: [0]*7)
        for k, (_, ref) in panel.items():
            kind = k.partition(":")[0]
            if kind not in kinds:
                continue
            n = len(ref)
            if n < 9 or k not in values or len(values[k]) < n:
                raise ValueError("need three complete thirds for "+k)
            text = values[k]
            selected = [read(text[j*n//3:(j+1)*n//3]) for j in range(3)]
            hits = [found==kind for found in selected]
            adjacent = sum(a is not None and a==b for a,b in zip(selected,selected[1:]))
            for group in (kind,"all"):
                for i,v in enumerate([1,*hits,all(hits),adjacent==2,adjacent]):
                    counts[group][i] += v
        if not counts:
            raise ValueError("no measured source rows")
        for group in sorted(counts):
            yield [label,group,*counts[group]]

    yield ["report","source","rows","first","middle","last","all_correct","one_source","adjacent"]
    for folder in folders:
        panel, _, writes = issued(folder)
        if original is None:
            original = panel
            yield from score("reference",panel,{k:y for k,(_,y) in panel.items()})
        elif panel != original:
            raise ValueError("different panels")
        yield from score(str(folder),panel,writes)


def contrast(paired, exchanged, ranges):
    panel, other = paired[0], exchanged[0]
    if panel != other:
        raise ValueError("the two panels differ")
    tests = defaultdict(dict)
    for group, first, second, lo, hi in ranges:
        a, b = int(lo), int(hi)
        if not group or first in tests[group]:
            raise ValueError("a repeated or unnamed comparison")
        if any(k not in run[1] for run in (paired,exchanged) for k in (first,second)):
            raise ValueError("missing writing prices")
        q, y = panel[first]
        p, z = panel[second]
        if y != z or p == q or not 0 <= a < b <= len(y):
            raise ValueError("need different prompts with one response and a valid interval")
        tests[group][first] = second, a, b
    if not tests:
        raise ValueError("no comparisons")
    yield ["group","measure","rows","bytes","paired","exchanged","paired_gap","exchanged_gap",
           "interaction","positive","tie","negative"]
    for group, questions in tests.items():
        for axis, kind in enumerate(("flow","arc")):
            n = better = same = worse = 0
            totals = [0]*5
            for first, (second,a,b) in questions.items():
                n += b-a
                x, u, y, v = [sum(z[axis] for z in run[1][k][a:b])
                              for run in (paired,exchanged) for k in (first,second)]
                effect = (u-x)-(v-y)
                for i, price in enumerate((x,y,u-x,v-y,effect)):
                    totals[i] += price
                better += effect > 0
                same += effect == 0
                worse += effect < 0
            yield [group,kind,len(questions),n,*(t*1000//(n<<reads.FRACTION) for t in totals),better,same,worse]


def assignments(panel, rows):
    # Each label is a target. Identify the donor by the exact bytes
    # supplied, independently of the names of the alternative rows.
    if not rows:
        raise ValueError("empty cycle")
    width = int(rows[0][3])
    if width<0:
        raise ValueError("negative donated length")
    head, donor, bypass, interval = {}, {}, {}, {}
    for key,step,two,n,lo,hi in rows:
        if key in interval or width!=int(n) or any(k not in panel for k in (key,step,two)):
            raise ValueError("inconsistent or repeated target")
        a,b = int(lo),int(hi)
        prompt,reply = panel[key]
        if not 0<=a<b<=len(reply) or not prompt or width>len(prompt):
            raise ValueError("empty or invalid interval")
        cut = width or len(prompt)
        if prompt[:cut] in head:
            raise ValueError("ambiguous source")
        head[prompt[:cut]] = key
        interval[key] = a,b
        for k,which in ((step,donor),(two,bypass)):
            q,y = panel[k]
            if y!=reply or (width and (width>len(q) or q[cut:]!=prompt[cut:])):
                raise ValueError("different target or undonated context")
            which[key] = q[:width] if width else q
    if set(donor.values())!=set(head):
        raise ValueError("one donor per target required")
    forward = {k:head[v] for k,v in donor.items()}
    for key,j in forward.items():
        if key==j or interval[key]!=interval[j] or bypass[key]!=donor[j]:
            raise ValueError("need a complete cycle with matched intervals and its second step")
    return forward,interval


def close_prices(forward, size, first, second):
    """First and second give differences from the intended price.
    Yield the total and then every single withdrawal in source order."""
    amount, n = sum(first.values()), sum(size.values())
    yield amount,n
    for before,i in forward.items():
        yield amount-first[i]-first[before]+second[before],n-size[i]


def cycles(paired, exchanged, ranges):
    if paired[0]!=exchanged[0]:
        raise ValueError("need comparisons on the same panel")
    by = defaultdict(list)
    for group,*row in ranges:
        if not group or len(row)!=6:
            raise ValueError("invalid cycle instruction")
        by[group].append(row)
    if not by:
        raise ValueError("no cycle comparisons")
    yield ["group","measure","rows","bytes","paired_gap","exchanged_gap","interaction",
           "paired_low","paired_high","low","high","positive","zero","negative"]
    for group,rows in by.items():
        turns,interval = assignments(paired[0],rows)
        size = {k:b-a for k,(a,b) in interval.items()}
        for axis,label in enumerate(("flow","arc")):
            scores = []
            for panel,prices in (paired,exchanged):
                one,two = {},{}
                for k,j,z,*_ in rows:
                    a,b = interval[k]
                    if any(t not in prices or len(prices[t])!=len(panel[t][1]) for t in (k,j,z)):
                        raise ValueError("incomplete cycle prices")
                    base,y,w = (sum(x[axis] for x in prices[t][a:b]) for t in (k,j,z))
                    one[k],two[k] = y-base,w-base
                scores.append(list(close_prices(turns,size,one,two)))
            trial,other = scores
            deltas = [(u-v,n) for (u,n),(v,_) in zip(trial,other,strict=True)]
            def scale(item):
                value,n = item
                return value*1000000//(n<<reads.FRACTION)
            gaps = list(map(scale,trial[1:]))
            effects = list(map(scale,deltas[1:]))
            yield [group,label,len(rows),trial[0][1],scale(trial[0]),scale(other[0]),scale(deltas[0]),
                   min(gaps),max(gaps),min(effects),max(effects),
                   *(sum(((x>0)-(x<0))==sign for x,_ in deltas[1:]) for sign in (1,0,-1))]


def words(block,lo=0,hi=None):
    # Keep exact byte positions even through an ill-formed write.
    # Joining after clipping can turn a shared prefix into a word.
    text = block.decode("utf8","surrogateescape")
    end = len(block) if hi is None else hi
    at,terms = 0,set()
    for letters,group in groupby(text,str.isalpha):
        word = "".join(group)
        stop = at + len(word.encode("utf8","surrogateescape"))
        if stop>end:
            break
        if letters and at>=lo:
            terms.add(word.casefold())
        at = stop
    return terms


def fenced(text):
    first = re.match(rb"^\s*```[^\n]*\n",text)
    if not first:
        return 0,0,0,0
    end = text.find(b"```",first.end())
    if end<0:
        return 1,0,0,0
    code = text[first.end():end]
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",SyntaxWarning)
        try:
            tree = ast.parse(code.decode("utf8"))
        except (UnicodeError,ValueError,SyntaxError,RecursionError):
            return 1,1,0,0
    return 1,1,int(bool(tree.body)),int(any(isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) for n in ast.walk(tree)))


def correspondence(panel, writes, rows):
    used, banned, prompts = {}, set(), set()
    for i,j,x,y in rows:
        if i in used or i not in writes or i not in panel or j not in panel:
            raise ValueError("missing or repeated reply")
        if panel[i][0] in prompts or panel[i][0]==panel[j][0] or panel[i][1]!=panel[j][1]:
            raise ValueError("need distinct requests and the same target in each contrast")
        prompts.add(panel[i][0])
        lo,hi = int(x),int(y)
        if not 0<=lo<hi<=len(panel[i][1]) or hi>len(writes[i]):
            raise ValueError("reply interval outside recorded bytes")
        used[i] = lo,hi
        banned.update(words(panel[i][0]) | words(panel[j][0]))
    def similarity(a,b):
        return Fraction(2*len(a&b),len(a)+len(b)) if a or b else Fraction(0)
    results = Counter()
    for i,j in combinations(used,2):
        lo,hi = max(used[i][0],used[j][0]),min(used[i][1],used[j][1])
        if lo>=hi:
            raise ValueError("no common reply interval")
        a,b,u,v = (words(z,lo,hi)-banned for z in (writes[i],writes[j],panel[i][1],panel[j][1]))
        own = similarity(a,u)+similarity(b,v)
        other = similarity(a,v)+similarity(b,u)
        results[(own>other)-(own<other)] += 1
    if not results:
        raise ValueError("need at least two comparable replies")
    fences = [sum(v) for v in zip(*(fenced(writes[i]) for i in used))]
    return [len(used),results[1],results[0],results[-1],*fences]


def replies(group, ranges, folders):
    with ranges.open(encoding="utf8") as fp:
        rows = [(i,j,x,y) for g,i,j,x,y in csv.reader(fp,delimiter="\t") if g==group]
    yield ["report","rows","intended","tied","exchanged","opened","closed","parsed","function"]
    baseline = None
    for folder in folders:
        panel,_,writes = issued(folder)
        if baseline is None:
            baseline = panel
            yield ["reference",*correspondence(panel,{i:y for i,(_,y) in panel.items()},rows)]
        elif panel!=baseline:
            raise ValueError("different panels")
        yield [str(folder),*correspondence(panel,writes,rows)]


def python_lines(text):
    """Of a write's nonblank lines after its first, those inside a run of whole lines that parses once dedented: the longest run
    from each line, a run whose statements are all bare names or constants not counted."""
    lines = text.split(b"\n")[1:]
    marked = [False]*len(lines)
    i = 0
    while i < len(lines):
        end = None
        for j in range(len(lines),i,-1):
            block = textwrap.dedent(b"\n".join(lines[i:j]).decode("utf8","surrogateescape"))
            if not block.strip():
                continue
            with warnings.catch_warnings():
                warnings.simplefilter("ignore",SyntaxWarning)
                try:
                    tree = ast.parse(block)
                except (ValueError,SyntaxError,RecursionError,MemoryError):
                    continue
            if any(not (isinstance(n,ast.Expr) and isinstance(n.value,(ast.Name,ast.Constant))) for n in tree.body):
                end = j
                break
        if end is None:
            i += 1
            continue
        marked[i:end] = [True]*(end-i)
        i = end
    nonblank = [k for k,line in enumerate(lines) if line.strip()]
    return sum(marked[k] for k in nonblank), len(nonblank)


def pairing(panel, writes):
    """Dialogue rows: nearer its own reference than the mean of the others, beyond every dialogue prompt's words; and more of its
    own prompt's words taken than the mean of the others'."""
    rows = sorted(k for k in panel if k.partition(":")[0]=="dialogue" and k in writes)
    if len(rows) < 2:
        return 0,0,0
    banned = set().union(*(words(panel[k][0]) for k in rows))
    said = {k:words(writes[k][:len(panel[k][1])]) for k in rows}
    def similarity(a,b):
        return Fraction(2*len(a&b),len(a)+len(b)) if a or b else Fraction(0)
    nearer = taken = 0
    for k in rows:
        others = [j for j in rows if j!=k]
        own = similarity(said[k]-banned,words(panel[k][1])-banned)
        rest = sum(similarity(said[k]-banned,words(panel[j][1])-banned) for j in others)/len(others)
        nearer += own>rest
        mine = len(said[k]&words(panel[k][0]))
        taken += mine*len(others) > sum(len(said[k]&words(panel[j][0])) for j in others)
    return len(rows),nearer,taken


def middles(folder):
    found = {}
    path = folder/"gauge.txt"
    if path.exists():
        for line in path.read_text(encoding="utf8",errors="replace").splitlines():
            m = re.match(r"gauge (her world|the world's going-on): .*millibits a letter \(middle\)=(\d+)",line)
            if m:
                found[m[1]] = int(m[2])
    return found.get("her world"), found.get("the world's going-on")


def coherence(first, folders):
    folders = list(folders)
    sources = defaultdict(dict)
    for label,group,rows,a,b,c,_,_,adjacent in continuity(first,folders):
        if group=="all" and label!="report":
            sources[label] = rows,a+b+c,2*rows-adjacent
    yield ["report","reading","rows","value","of"]
    baseline = None
    for folder in folders:
        panel,_,writes = issued(folder)
        reads_of = [("reference",{k:y for k,(_,y) in panel.items()})] if baseline is None else []
        if baseline is None:
            baseline = panel
        elif panel!=baseline:
            raise ValueError("different panels")
        for label,values in reads_of+[(str(folder),writes)]:
            code = [python_lines(values[k]) for k in panel if k.partition(":")[0]=="code" and k in values]
            yield [label,"code_lines_parsed",len(code),sum(a for a,_ in code),sum(b for _,b in code)]
            rows,own,jumps = sources[label]
            yield [label,"thirds_own_source",rows,own,3*rows]
            yield [label,"source_jumps",rows,jumps,2*rows]
            n,nearer,taken = pairing(panel,values)
            yield [label,"dialogue_nearer_own_reference",n,nearer,n]
            yield [label,"dialogue_own_prompt_taken",n,taken,n]
            if label!="reference":
                her,world = middles(folder)
                yield [label,"middle_mb_letter_her_world","-",her if her is not None else "-",world if world is not None else "-"]


if __name__ == "__main__":
    if len(sys.argv)<3:
        raise SystemExit(__doc__)
    if sys.argv[1] == "repeats":
        result = repeats(map(Path,sys.argv[2:]))
    elif sys.argv[1] == "continuity":
        if len(sys.argv) < 4:
            raise SystemExit(__doc__)
        result = continuity(Path(sys.argv[2]),map(Path,sys.argv[3:]))
    elif sys.argv[1] == "coherence":
        if len(sys.argv) < 4:
            raise SystemExit(__doc__)
        result = coherence(Path(sys.argv[2]),map(Path,sys.argv[3:]))
    elif sys.argv[1] == "replies":
        if len(sys.argv)<5:
            raise SystemExit(__doc__)
        result = replies(sys.argv[2],Path(sys.argv[3]),map(Path,sys.argv[4:]))
    elif sys.argv[1] in ("contrast","cycles"):
        if len(sys.argv) != 5:
            raise SystemExit(__doc__)
        with Path(sys.argv[4]).open(encoding="utf8") as f:
            rows = list(csv.reader(f,delimiter="\t"))
        measure = cycles if sys.argv[1]=="cycles" else contrast
        result = measure(writing(Path(sys.argv[2])),writing(Path(sys.argv[3])),rows)
    else:
        result = matched([measured(Path(p)) for p in sys.argv[1:]])
    for line in result:
        print(*line,sep="\t")
