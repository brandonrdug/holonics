"""Prepare a second public proxy panel without any shared 32-byte strings.
Use in a Holonics checkout with access to the same HELD files.
The input panel must be the one produced by public_colab_pack.py.
"""

from pathlib import Path
import argparse
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
from athena_screen import panel_rows, unescape
from public_colab_pack import iter_store_docs, escape


def chunks(text):
    return {text[i : i + 32] for i in range(len(text) - 31)}


def items(dom, store, gsm):
    if dom == "math":
        for line in gsm.read_text(encoding="utf8").splitlines():
            q = json.loads(line)["question"].strip().encode()
            cut = q.find(b" ", 48, 120)
            if cut < 0 or len(q) - cut - 1 < 40:
                continue
            yield q[: cut + 1], q[cut + 1 :]
        return
    for doc in iter_store_docs(store, dom, held=True):
        if len(doc) < 620:
            continue
        cut = doc.find(b" ", 100, 220)
        if cut < 0:
            cut = doc.find(b"\n", 80, 220)
        if cut < 0:
            continue
        yield doc[: cut + 1], doc[cut + 1 : cut + 385]


def build(panel, store, gsm):
    base = {k: p + y for k, p, y in panel_rows(panel)}
    seen = set().union(*(chunks(v) for v in base.values()))
    rows = []
    for source, dom in [
        ("books", "books"),
        ("science", "science"),
        ("code", "code"),
        ("math", "math"),
        ("wikidata", "wiki"),
    ]:
        n = 0
        for j, (prompt, target) in enumerate(items(source, store, gsm)):
            prompt, target = escape(prompt), escape(target)
            content = unescape(prompt) + unescape(target)
            if j < 16:
                if content != base[dom + ":" + str(j)]:
                    raise ValueError("original panel and source do not agree")
                continue
            parts = chunks(content)
            if not parts or not parts.isdisjoint(seen):
                continue
            seen.update(parts)
            rows.append(f"{dom}:{n}\t".encode() + prompt + b"\t" + target + b"\n")
            n += 1
            if n == 16:
                break
        if n != 16:
            raise ValueError("too few unused " + dom + " passages")
        print(dom, "accepted", n, "considered after original 16", j - 15, file=sys.stderr)
    return b"".join(rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("panel", "store", "gsm8k_test"):
        ap.add_argument(arg, type=Path)
    args = ap.parse_args()
    sys.stdout.buffer.write(build(args.panel, args.store, args.gsm8k_test))
