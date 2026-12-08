#!/usr/bin/env python3
"""Controls of tools/raster_panel.py on synthetic images (idx files written here, so no download runs): a marked slice holds the
unmarked slice's samples in the same order with a line's end after every row, under the same chart; the unmarked panels keep the
form the first raster arm read; a write equal to its reference reads alike marked and unmarked; a short marked row is filled with
the background and counted; and the planted ruler reads the two slices alike."""
import gzip
import os
import subprocess
import sys
import tempfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import raster_panel as rp  # noqa: E402
from walk import Walk  # noqa: E402

TOOL = os.path.join(HERE, "raster_panel.py")
NL = b"\n"


def run(*args):
    p = subprocess.run([sys.executable, "-I", TOOL, *args], capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit(f"raster_panel {' '.join(args[:2])} failed: {p.stderr[-600:]}")
    return p.stdout


def idx_images(path, images):
    head = bytes([0, 0, 8, 3]) + b"".join(int(n).to_bytes(4, "big") for n in images.shape)
    with gzip.open(path, "wb") as f:
        f.write(head + images.astype(np.uint8).tobytes())


def idx_labels(path, labels):
    with gzip.open(path, "wb") as f:
        f.write(bytes([0, 0, 8, 1]) + len(labels).to_bytes(4, "big") + np.asarray(labels, dtype=np.uint8).tobytes())


def strokes(n, walk):
    """Images of a slanted stroke with a soft edge, its column, slant and levels in a fixed order (walk.py), on a background of
    zeros (the atom)."""
    out = np.zeros((n, 28, 28), dtype=np.int64)
    for k in range(n):
        col, slant = walk.digits([16, 3])
        col, slant = col + 6, slant - 1
        for r in range(4, 24):
            c = int(np.clip(col + slant * (r - 14) // 4, 1, 26))
            out[k, r, c] = walk.between(230, 256)
            out[k, r, c - 1] = max(out[k, r, c - 1], walk.between(1, 200))
            out[k, r, c + 1] = max(out[k, r, c + 1], walk.between(1, 200))
    return out


def written(panel, out, edit=None):
    """A forms table whose writes are their references (changed by `edit` where given)."""
    with open(panel) as f, open(out, "w") as g:
        for line in f.read().rstrip("\n").split("\n"):
            label, prompt, reference = line.split("\t")
            w = rp.unhex(reference)
            if edit:
                w = edit(label, w)
            g.write(f"{label}\t{prompt}\t{rp.hexed(w)}\t{reference}\n")


def means(text):
    return [l for l in text.split("\n") if l.startswith(("MEAN ", "LOOKS", "NAMES"))]


def main():
    walk = Walk()
    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, "src")
        os.makedirs(src)
        tr, ho = strokes(40, walk), strokes(24, walk)
        idx_images(os.path.join(src, "tr-images.gz"), tr)
        idx_labels(os.path.join(src, "tr-labels.gz"), [k % 10 for k in range(40)])
        idx_images(os.path.join(src, "ho-images.gz"), ho)
        idx_labels(os.path.join(src, "ho-labels.gz"), [k % 10 for k in range(24)])
        files = [os.path.join(src, f) for f in ("tr-images.gz", "tr-labels.gz", "ho-images.gz", "ho-labels.gz")]
        plain, marked = os.path.join(tmp, "plain"), os.path.join(tmp, "marked")
        run("write", plain, *files, "rast", "20", "--passes", "2")
        run("write", marked, *files, "rast", "20", "--passes", "2", "--marked")

        same = open(os.path.join(plain, "CHART_rast.tsv")).read() == open(os.path.join(marked, "CHART_rast.tsv")).read()
        assert same, "the marked slice's chart differs from the unmarked slice's"
        bound = open(os.path.join(marked, "BOUNDARY_rast.tsv")).read()
        assert "row_mark\t0A\n" in bound and "row_mark" not in open(os.path.join(plain, "BOUNDARY_rast.tsv")).read()
        print("raster-panel control the marked slice keeps the chart and states its mark: ok")

        level, _ = rp.chart_of(plain, "rast")
        for stem in ("DOCS", "HELD"):
            sizes = {}
            for d in (plain, marked):
                index = [l.split("\t") for l in open(os.path.join(d, f"{stem}_rast.tsv")).read().rstrip("\n").split("\n")[1:]]
                body = open(os.path.join(d, f"{stem}_rast.bin"), "rb").read()
                docs, at = [], 0
                for row in index:
                    docs.append(body[at:at + int(row[2])])
                    at += int(row[2])
                sizes[d] = docs
            for a, b in zip(sizes[plain], sizes[marked]):
                assert len(a) == rp.FRAME + 3 and len(b) == rp.FRAME + rp.LINE + 2, (len(a), len(b))
                fa, fb = rp.framed(a, level), rp.framed(b, level)
                assert np.array_equal(rp.samples_of(fa, level), rp.samples_of(fb, level)), "a marked image's samples differ"
                assert all(fb[k * (rp.LINE + 1) + rp.LINE:k * (rp.LINE + 1) + rp.LINE + 1] == NL for k in range(rp.LINE)), "a row lacks its mark"
                assert (a[0] in level) == (b[0] in level), "the order of image and name differs"
                name_a = a[rp.FRAME + 1:] if a[0] in level else a[:2]
                name_b = b[len(fb):] if b[0] in level else b[:2]
                assert name_a == name_b, "the name differs"
        print("raster-panel control a marked document is the unmarked one with a line's end after every row: ok")

        pp, pm = os.path.join(tmp, "pp"), os.path.join(tmp, "pm")
        run("panel", plain, "rast", pp)
        run("panel", marked, "rast", pm)
        held = rp.held_of(plain, "rast")
        for line in open(os.path.join(pp, "panel_rast_name.tsv")).read().rstrip("\n").split("\n"):
            label, prompt, reference = line.split("\t")
            k = int(label.rsplit(":h", 1)[1])
            image = held[k][2][:rp.FRAME]
            assert rp.unhex(prompt) == image + NL and rp.unhex(reference) == str(held[k][1]).encode() + NL
        for line in open(os.path.join(pp, "panel_rast_finish.tsv")).read().rstrip("\n").split("\n"):
            label, prompt, reference = line.split("\t")
            p, r = rp.unhex(prompt), rp.unhex(reference)
            assert len(p) == rp.SHOWN and len(r) == rp.FRAME - rp.SHOWN + 3 and r.endswith(NL + label.split(":")[1].encode() + NL)
        for line in open(os.path.join(pm, "panel_rast_finish.tsv")).read().rstrip("\n").split("\n"):
            label, prompt, reference = line.split("\t")
            p, r = rp.unhex(prompt), rp.unhex(reference)
            assert len(p) == rp.SHOWN + rp.SHOWN // rp.LINE and p.endswith(NL) and len(r) == 408, (len(p), len(r))
        print("raster-panel control the unmarked panels keep the first arm's form, and the marked ones carry their rows' ends: ok")

        reads = {}
        for tag, d in (("plain", pp), ("marked", pm)):
            forms = [os.path.join(tmp, f"{tag}_{k}.written") for k in ("finish", "name", "draw")]
            for k, f in zip(("finish", "name", "draw"), forms):
                written(os.path.join(d, f"panel_rast_{k}.tsv"), f)
            reads[tag] = run("read", os.path.join(plain, "CHART_rast.tsv"), *forms, "--means", os.path.join(pp, "MEANS_rast.tsv"))
        assert means(reads["plain"]) == means(reads["marked"]) and means(reads["plain"]), "the two forms read differently"
        assert "ROWS her rows" in reads["marked"] and "ROWS" not in reads["plain"]
        full = [l for l in reads["marked"].split("\n") if l.startswith("ROWS")]
        assert all(l.split()[3] == l.split()[7] for l in full), full
        print("raster-panel control a write equal to its reference reads alike marked and unmarked: ok")

        def short(label, w):
            if "-finish:" not in label:
                return w
            return w[:5] + w[5 + 3:]   # her first row three samples short, its mark kept
        f = os.path.join(tmp, "short.written")
        written(os.path.join(pm, "panel_rast_finish.tsv"), f, short)
        text = run("read", os.path.join(plain, "CHART_rast.tsv"), f)
        rows = [l for l in text.split("\n") if l.startswith("ROWS")][0].split()
        assert int(rows[3]) - int(rows[7]) == 20, rows   # one short row in each of the 20 finish rows
        lv, _ = rp.chart_at(os.path.join(plain, "CHART_rast.tsv"))
        first = open(f).read().split("\n")[0].split("\t")
        got, _, lengths = rp.split_marked(rp.unhex(first[2]), lv)
        assert lengths[0] == rp.LINE - 3 and len(got) == len(lengths) * rp.LINE and list(got[rp.LINE - 3:rp.LINE]) == [0, 0, 0]
        print("raster-panel control a short marked row is filled with the background and counted: ok")

        a, b = run("plant", plain, "rast"), run("plant", marked, "rast")
        assert a == b, "the planted ruler reads the two slices differently"
        print("raster-panel control the planted ruler reads the marked slice as the unmarked: ok")
    print("raster-panel controls: all held")


if __name__ == "__main__":
    main()
