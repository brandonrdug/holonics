#!/usr/bin/env -S python3 -I
"""lined_panel.py PANEL OUT: a panel laid as a training region lays its records (the formal thread, December 2 09:50 UTC).

Each row's prompt becomes its kind's previous row (the kind's last for its first) as a known record, prompt then reference then a line
end, followed by the row's own prompt; its reference is closed by its line end. A fourth field gives the acts' places in octets of the new
prompt, `A2,Q`: the earlier record's act runs from 0 (its question) through A2 (its answer) to Q, where the row's own question begins and
its act's answer at the prompt's end. Read by `read-panel-code`, `write-next` and `read-kind-parts`, which lay both records as acts, so
the place before the row's question is a line end (the close reads it) and an earlier act of the same template stands (the tail law
reads it). A layout of the panel's own rows, nothing else added.
"""
import sys


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    rows = [line.rstrip("\n").split("\t") for line in open(argv[0]) if line.strip()]
    kind = lambda label: ":".join(label.split(":")[:2])
    by = {}
    for i, r in enumerate(rows):
        by.setdefault(kind(r[0]), []).append(i)
    out = []
    unesc = lambda t: t.replace("\\n", "\n")
    for i, (label, prompt, reference) in enumerate(rows):
        same = by[kind(label)]
        j = same[(same.index(i) - 1) % len(same)]
        p2, r2 = unesc(rows[j][1]), unesc(rows[j][2])
        a2 = len(p2.encode())
        q = a2 + len((r2 + "\n").encode())
        new_prompt = p2 + r2 + "\n" + unesc(prompt)
        esc = lambda t: t.replace("\n", "\\n")
        out.append(f"{label}\t{esc(new_prompt)}\t{esc(unesc(reference) + chr(10))}\t{a2},{q}")
    with open(argv[1], "w") as fh:
        fh.write("\n".join(out) + "\n")
    print(f"LINED rows={len(out)} kinds={len(by)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
