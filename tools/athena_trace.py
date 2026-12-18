"""Exact provenance of text windows in complete private writes.

Each matching window is 32 bytes, the same size as a protected block
on the exclusion screen. A byte can have several possible sources.
The intervals document literal overlap only. A source never supplies a
name, weight or other input to Athena. The longest match may cross an
interval boundary, even where no single source can claim the window.
"""
from array import array
from collections import Counter
from itertools import groupby
from pathlib import Path
import subprocess

from athena_screen import LONG, panel_rows
import logic_panel as lp


HELPER = Path(__file__).resolve().parent.parent / "build/athena_marks"
WINDOW = 32


def intervals(paths):
    """Read the checked source intervals in the order of the ledger."""
    for path in paths:
        with path.open("rb") as f, path.with_suffix(".tsv").open() as index:
            if next(index).split() != ["offset","length","source"]:
                raise ValueError("invalid interval names")
            for row in index:
                pos, n, name = row.split()
                if int(pos) != f.tell() or int(n) < 1:
                    raise ValueError("noncontiguous intervals")
                left = int(n)
                while left:
                    block = f.read(min(left,1 << 20))
                    if not block:
                        raise ValueError("incomplete interval")
                    yield name, block
                    left -= len(block)
            if f.read(1):
                raise ValueError("incomplete source coverage")


def direct(a, runs, width):
    """The same suffix walk as ReleaseAutomaton.mark, preserving sources."""
    state = matched = current = stable = 0
    best = [0]*len(a.trans)
    source = [0]*len(a.trans)
    for tag, block in runs:
        if current != tag:
            current, stable = tag, 0
        for c in block:
            stable += 1
            while state and c not in a.trans[state]:
                state = a.link[state]
                matched = a.length[state]
            state = a.trans[state].get(c,0)
            matched = matched+1 if state else 0
            if matched > best[state]:
                best[state] = matched
            if matched >= width and stable >= width:
                source[state] |= current
    return best,source


def native(a, runs, width):
    """Send the same deterministic automaton to the exterior C reader.

    A transition's index is its rank in the set of its row's octets.
    The release separator (256) cannot occur in any teaching file.
    """
    nodes, edges = array("Q"), array("Q")
    for i, row in enumerate(a.trans):
        nodes.extend((max(a.link[i],0),a.length[i]))
        masks = [0]*4
        for c in row:
            if c < 256:
                masks[c//64] |= 1 << (c%64)
        first = len(edges)
        for mask in masks:
            nodes.extend((first,mask))
            first += mask.bit_count()
        edges.extend(row[c] for c in sorted(row) if c < 256)
    n = len(a.trans)
    with subprocess.Popen([HELPER],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        try:
            p.stdin.write(array("Q",(n,len(edges),width)))
            p.stdin.write(nodes)
            p.stdin.write(edges)
            for tag, block in runs:
                if block:
                    p.stdin.write(array("Q",(len(block),tag)))
                    p.stdin.write(block)
            p.stdin.write(array("Q",(0,0)))
            p.stdin.close()
            result = array("Q")
            result.frombytes(p.stdout.read())
        except BaseException:
            p.kill()
            raise
        if p.wait() or len(result) != n+n:
            raise ValueError("incomplete provenance walk")
    return result[:n],result[n:]


def mark(releases, runs, width=WINDOW, reader=None):
    """Return per-ending-position lengths and the union of source bits."""
    if width < 1:
        raise ValueError("empty window")
    letters = []
    for value in releases:
        letters.extend(value)
        letters.append(256)
    a = lp.ReleaseAutomaton(letters)
    if reader is None:
        reader = native if HELPER.is_file() else direct
    best, source = reader(a,runs,width)
    lengths = a.matching_statistics(best)
    # For every suffix of width W there is exactly one state v with
    # length(link(v)) < W <= length(v). Gather all its occurrences
    # from the longer suffixes, then distribute the union to their ends.
    for v in reversed(a.order):
        if v and a.length[a.link[v]] >= width:
            source[a.link[v]] |= source[v]
    for v in a.order:
        if v and a.length[a.link[v]] >= width:
            source[v] = source[a.link[v]]
    result, pos = [], 0
    for value in releases:
        end = pos+len(value)
        result.append((lengths[pos:end],[source[x] for x in a.prefix_state[pos:end]]))
        pos = end+1
    return result


def origins(value, masks, width=WINDOW):
    """The union of all matching text windows covering each byte.

    Ignore runs entirely of whitespace, and windows containing rasters,
    when assigning a source. Keep both in the unfiltered match length.
    """
    tags = [0]*len(value)
    for end, mask in enumerate(masks,1):
        if mask:
            window = value[end-width:end]
            if not window.strip() or min(window)<8:
                continue
            for i in range(end-width,end):
                tags[i] |= mask
    start = 0
    for tag, part in groupby(tags):
        length = sum(1 for _ in part)
        if tag:
            yield start,length,tag
        start += length


def report(folder, panel, lines, aligned, paths):
    raw = {}
    for line in lines:
        if line.startswith("gauge octets="):
            key, data = line.split("=",1)[1].split(" ",1)
            raw[key] = bytes.fromhex(data)
    rows = []
    for key, _, ref in panel_rows(panel):
        kind = key.split(":")[0]
        if kind in LONG or kind == "prose":
            rows.append((key,"write",raw[key]))
            if kind != "prose":
                rows.append((key,"reference",ref))
    names = {}

    def tagged():
        for name, block in intervals(paths):
            bit = names.setdefault(name,1 << len(names))
            if bit.bit_length()>64:
                raise ValueError("too many distinct sources in one report")
            yield bit,block

    matches = mark(aligned+[value for _,_,value in rows],tagged())
    with (folder/"full.tsv").open("x") as out, (folder/"origins.tsv").open("x") as trace:
        print("row\tside\tbytes\tpixels\ttokens\tagain_per_mille\tdistinct_per_mille\tlongest_match\ttext_overlap\tshared\tleading_source\tunique_leading_bytes",file=out)
        print("row\tside\toffset\tlength\tsources",file=trace)
        for (key,side,value), (lens,masks) in zip(rows,matches[len(aligned):],strict=True):
            text = value.translate(None,bytes(range(8)))
            counts = lp.counts(text)
            hits = shared = 0
            by = Counter()
            for pos,n,mask in origins(value,masks):
                which = [name for name,bit in names.items() if mask & bit]
                print(key,side,pos,n,",".join(which),sep="\t",file=trace)
                hits += n
                if len(which)==1:
                    by[which[0]] += n
                else:
                    shared += n
            who = max(by,key=by.get,default="-")
            print(key,side,len(value),len(value)-len(text),counts["tokens"],
                  *(counts[x]*1000//max(1,counts["tokens"]) for x in ("again","distinct")),
                  max(lens,default=0),hits,shared,who,by[who],sep="\t",file=out)
    return [max(lens,default=0) for lens,_ in matches[:len(aligned)]]
