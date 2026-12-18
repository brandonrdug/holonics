"""Read a private curriculum checkpoint, including the actual writes.

python3 tools/athena_checkpoint.py ROOT STATE OUT WRITTEN SPOKEN JUDGE

ROOT is the directory prepared by athena_curriculum.py. STATE is a saved
instance, OUT a new private directory. The last three arguments are paths
to the two held 500-item digit panels and the independent judge's examples.
Run under the usual card and host locks. The report checks a prefix of
complete parts, including joins. The input path in the ledger may be an
earlier copy of the part. Every byte count and digest must agree.
"""
from collections import Counter
import csv
import io
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

from athena_curriculum import digest, parts, screen_stream, settings
from athena_screen import LONG, panel_rows
import athena_trace
import logic_panel as lp


HEADER = b"file\toctets\tsha256\tsegment\tfrom\tto\tmoments\n"
FORMAT = b"athena-state-4\0"


def history(state):
    """Read the authoritative ledger before trusting a file beside it.

    athena_io starts with four dimensions, three truth values, the
    budget, depth, line and ownership, then the length of the ledger.
    The format writes these values as the host's size_t. A signal
    between the two renames must not silently mislabel a checkpoint.
    """
    exterior = (state/"heard.tsv").read_bytes()
    layout = struct.Struct("@12N")
    with (state/"state").open("rb") as f:
        if f.read(len(FORMAT)) != FORMAT:
            raise ValueError("unknown instance format")
        head = f.read(layout.size)
        if len(head) != layout.size:
            raise ValueError("incomplete instance header")
        n = layout.unpack(head)[-1]
        if len(exterior) != n + len(HEADER) or HEADER + f.read(n) != exterior:
            raise ValueError("ledger differs from saved state")
    return list(csv.DictReader(io.StringIO(exterior.decode("utf-8")),delimiter="\t"))


def ledger(state, root):
    paths = []
    panel = digest(root / "panel.tsv")
    for i, row in enumerate(history(state)):
        path = Path(row["file"])
        meta = json.loads(path.with_suffix(".json").read_text())
        n = path.stat().st_size
        if (i >= len(parts()) or n != parts()[i] or meta["part"] != i or meta["bytes"] != n or
                row["segment"] != "0" or row["from"] != "0" or int(row["to"]) != n or int(row["octets"]) != n or
                row["sha256"] != meta["sha256"] or digest(path) != row["sha256"] or meta["panel"] != panel):
            raise ValueError(f"inconsistent checkpoint part {i}")
        paths.append(path)
    if not paths:
        raise ValueError("empty curriculum ledger")
    return paths


def receipts(folder, panel):
    wanted = list(panel_rows(panel))
    with (folder / "ask.tsv").open(encoding="utf-8", errors="replace", newline="\n") as f:
        table = [row.rstrip("\n").split("\t") for row in f]
    with (folder / "ask.err").open(encoding="utf-8", errors="replace", newline="\n") as f:
        lines = f.readlines()
    if [row[0] for row in table if len(row) == 4] != [key for key, _, _ in wanted] or len(table) != len(wanted):
        raise ValueError("incomplete writes")
    raw, flows, totals = {}, {}, {}
    for row in lines:
        if row.startswith("gauge octets="):
            key, value = row.split("=", 1)[1].split(" ", 1)
            raw[key] = bytes.fromhex(value)
        elif row.startswith("gauge flows="):
            key, *values = row.split("=", 1)[1].split()
            flows[key] = [int(v) for v in values]
        elif row.startswith("gauge row="):
            m = re.match(r"gauge row=(\S+) her write millibits a letter=(\d+) of (\d+).*?world-zero=(\d+) raster-octets=(\d+)", row)
            if not m:
                raise ValueError("missing byte totals")
            totals[m[1]] = tuple(map(int,m.groups()[1:]))
    per_kind = {}
    with (folder / "writes.txt").open("x", encoding="utf-8") as out:
        for key, prompt, ref in wanted:
            kind = key.split(":")[0]
            if kind != "prose" and kind not in LONG:
                continue
            mb, n, zeros, pixels = totals[key]
            value = raw[key]
            if len(value) != n or pixels != sum(x < 8 for x in value):
                raise ValueError(f"wrong emission count for {key}")
            if ref.strip(b".") and (len(flows[key]) != len(ref) or flows[key].count(0) != zeros):
                raise ValueError(f"wrong reference count for {key}")
            # Keep every complete write. The hex receipt is lossless,
            # even when the displayed text has no Unicode decoding.
            print(key, f"({n} bytes, {mb} millibits per byte, {pixels} raster bytes)", file=out)
            for title, data in (("Prompt",prompt),("Athena",value),("Reference",ref if ref.strip(b".") else b"")):
                if data:
                    print(title, file=out)
                    print(data.decode("utf-8","backslashreplace").translate(ESCAPE),file=out)
            print(file=out)
            if kind == "prose":
                continue
            for side, text in (("write",value[:len(ref)]),("reference",ref)):
                counts = per_kind.setdefault((kind,side),Counter())
                counts.update(lp.counts(text.translate(None,bytes(range(8)))))
                counts["bytes"] += len(text)
                counts["pixels"] += sum(x < 8 for x in text)
                counts["rows"] += 1
    with (folder / "language.tsv").open("x",encoding="utf-8") as out:
        print("kind\tside\trows\tbytes\tpixels\ttokens\tagain_per_mille\tdistinct_per_mille\tmarks_per_mille",file=out)
        for (kind,side), count in per_kind.items():
            t = count["tokens"]
            print(kind, side, count["rows"], count["bytes"], count["pixels"], t,
                  *(1000*count[k]//max(t,1) for k in ("again","distinct","marks")),sep="\t",file=out)
    return table, lines


ESCAPE = {i:f"\\x{i:02x}" for i in range(32) if i not in (9,10)}


def checkpoint(root, state, out, written, spoken, judge, binary):
    paths = ledger(state,root)
    inputs = settings(root)
    panel = root / "panel.tsv"
    if digest(inputs["written"]) != digest(written) or digest(inputs["six"] / "folds/4-held") != digest(spoken):
        raise ValueError("wrong digit panels for this curriculum")
    arms = {p.parent.name for p in paths[1:]}
    if len(arms)>1 or not arms.issubset({"retention","recurrent"}):
        raise ValueError("mixed or unknown curriculum after the common first part")
    screen_stream(root,paths,"retention" in arms)
    print("screen clear",sum(x.stat().st_size for x in paths),"bytes",flush=True)
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    command = [str(binary),"ask",str(state),str(panel),"card","forks=8","asks=16",
               f"shown={written}:500",f"shown={spoken}:500",f"judge={judge}",f"drawn={out/'drawn.pgm'}"]
    with (out / "ask.tsv").open("xb") as f, (out / "ask.err").open("xb") as err:
        subprocess.run(command,stdout=f,stderr=err,check=True)
    table, lines = receipts(out,panel)
    with (out / "read.txt").open("x") as f:
        subprocess.run([sys.executable,str(Path(lp.__file__)),"read",str(out / "ask.tsv")],stdout=f,check=True)
    gauges = lp.gauge(table,lines,paths,lambda aligned,files: athena_trace.report(out,panel,lines,aligned,files))
    (out / "gauge.txt").write_text("\n".join(gauges)+"\n",encoding="utf-8")
    for line in lines:
        if line.startswith(("names","votes","drawings","gauge kind=")):
            print(line,end="")
    print((out / "read.txt").read_text(),end="")
    for line in gauges[-3:]:
        print(line)
    files = [binary,panel,state/"heard.tsv",state/"state",written,spoken,judge,*paths]
    files += [p.with_suffix(s) for p in paths for s in (".json",".tsv")]
    (out/"checksums.tsv").write_text("".join(f"{digest(f)}\t{f}\n" for f in files),encoding="utf-8")
    print("Complete writes in",out/"writes.txt")
    for field in ("names shown asked=500 ", "names shown2 asked=500 ", "drawings in the judge's alphabet="):
        if not any(line.startswith(field) for line in lines):
            raise ValueError(f"missed a sensory measurement {field}")


if __name__ == "__main__":
    if len(sys.argv) not in (7,8):
        raise SystemExit(__doc__+"The final optional argument is the executable (default build/athena).")
    checkpoint(*map(Path,sys.argv[1:7]),Path(sys.argv[7] if len(sys.argv)==8 else "build/athena"))
