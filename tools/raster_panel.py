#!/usr/bin/env -S python3 -I
"""A still image read as a wave whose period is its line, beside its name: the slice, its held panels and their ruler.

Why one codec (December 2): a raster scan reads an image a line at a time, so the image is one stream of samples whose line is its
period and whose frame is a period of periods, as a television's signal is. Nothing then differs from a voice but the clock and the
periods, and the image takes the chart every sampled wave takes (`wave_passage.cuts_of`: thirteen levels of equal mass on the octets
no UTF-8 text holds, an atom alone in its level). On MNIST's training stream the sample one line back tells as much as the one before
it (correlation 0.811 at a lag of 28 against 0.809 at 1), the line back moved by one place tells next (0.741 at 27, 0.629 at 29),
and 89% of the ink stands under ink in the line above within one place: a line is the line above copied and moved by the stroke's
slant, with strokes born and spent. That is the copy at a lag of the moves, the period of a voice, and the chain of states of an
unfolding, each line one step from the last (the record of December 2 on the raster).

Why beside its name (the speech pairs' form, `speech_pairs.py`): a document is the image and its digit, so the image's places stand in
one region with the symbol her arithmetic and her moves already hold, and one passage asks both ways: an image then its name, or a name
then its image: the k-th image of its file is written image first on the passes r where k + r is even, so over two passes every
image is read both ways.

  document   image first:  the 784 samples' octets in raster order, a line's end, the digit, a line's end
             name first:   the digit, a line's end, the 784 samples' octets, a line's end
             marked (`--marked`, December 3): each of the image's 28 rows followed by a line's end, the row's own boundary as a
             space is a word's and as a television's line sync is its scan's, so the image's last row's end is the line's end
             before the name: image first, the 28 marked rows, the digit, a line's end; name first, the digit, a line's end, the 28
             marked rows (814 octets either way, against 787 unmarked)
  chart      `wave_passage.cuts_of` on the training images' samples (values 0 to 255), level r written as octet o_r, ascending
  held       MNIST's test images (its own writers, none of whom wrote a training image): the first HELD in the file's order
  passes     the training images written R times, the r-th pass a stride apart by lap r of `walk.order` (each pass its own order, no
             image followed by the same one in two passes), so the slice stands at R times its share of a pass (the cut's quota is
             a slice's octets); the held documents once

Usage:
  raster_panel.py write OUT TRAIN_IMAGES TRAIN_LABELS HELD_IMAGES HELD_LABELS NAME HELD [--passes R] [--marked]
  raster_panel.py panel SLICE NAME OUT_DIR [SHOWN]
  raster_panel.py read CHART FORMS_WRITTEN [FORMS_WRITTEN ...] [--png OUT.png] [--means MEANS_NAME.tsv]
  raster_panel.py plant SLICE NAME

`write` reads `idx` files as MNIST publishes them and writes the slice NAME under OUT in `corpus_passage.py`'s form (`DOCS_NAME.bin`,
`DOCS_NAME.tsv`, `IDS_NAME.txt` and the `HELD_` three), `CHART_NAME.tsv` and `BOUNDARY_NAME.tsv`, and prints the slice's `STORE.tsv`
rows; `wave_passage.py join` joins it to a store. A marked slice states `row_mark 0A` in its boundary; its chart is the unmarked
slice's (the marks are no samples). Outside the machine: a boundary codec, and no sample is changed.

`panel` writes three forms tables for `athena ... write-next` from the slice's held documents, every field `hex:`
(`label<TAB>prompt<TAB>reference`): `panel_NAME_finish.tsv`, an image's first SHOWN samples (392 where not given: its top fourteen
lines; 32 rows, three of each digit first) and the rest of the image-first document as reference (the rest of the image, its line's
end, its name, its line's end: write 395); `panel_NAME_name.tsv`, every held image whole and its line's end, the reference its name
and its line's end (write 2); `panel_NAME_draw.tsv`, a digit and its line's end, the reference a held image of that digit and its line's
end (two rows a digit; write 785); and `MEANS_NAME.tsv`, each digit's mean image over the training documents' first pass, a ruler's
table that says which digit a write looks like. On a marked slice the prompts and references carry their rows' ends (write 408, 2 and
812), and the held images and the means are the unmarked slice's.

`read` reads `write-next`'s `forms.written` (`label<TAB>prompt<TAB>written<TAB>reference`). Of a written image, beside the reference's:
how many samples she wrote before an octet the chart does not hold, `ink` (the share of samples whose level's middle stands at half the
range or more), `under` (the share of her ink standing under ink in the line above within one place: the copy at a lag of one line,
moved by at most one), `same` (the share of samples at the level one line back), `grey` (the share at the levels between the
background's and the three heaviest: a stroke smeared over its neighbours, the centroid) and `born` (ink with no ink in the line above
within two places and none just before it: a stroke begun from nothing, the alias), and the name she wrote after it. Of a name row, the
digit she wrote against the image's. A marked write is read row by row as she marked it: a row she ends early is filled with the
background to 28 samples and a longer one cut at 28, so the measures stand on the same raster as an unmarked write's, and `ROWS`
counts her rows and those exactly 28 samples long. With `--means`, the digit whose mean image a written image correlates with most, beside the
reference's (the ruler's own reading). With `--png`, the images as pictures: the reference, then her write, a red line under the prompt.

`plant` holds the ruler to planted writes on the held images: the reference itself, each line copied from the line above moved by one
place (`under` 1), and the reference's own levels laid a stride apart (`walk.order`: no two neighbours stay neighbours, so `under`
falls near the ink's share). A ruler: it reads writes and draws its
own planted ones, and trains nothing.
"""
import gzip
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wave_passage  # noqa: E402
from walk import Walk  # noqa: E402

LINE, FRAME = 28, 784
SHOWN = 392
FINISH_ROWS, DRAW_A_DIGIT = 32, 2
NL = b"\n"


def idx(path):
    raw = open(path, "rb").read()
    if path.endswith(".gz"):
        raw = gzip.decompress(raw)
    dims = raw[3]
    shape = [int.from_bytes(raw[4 + 4 * k:8 + 4 * k], "big") for k in range(dims)]
    return np.frombuffer(raw, np.uint8, offset=4 + 4 * dims).reshape(shape)


def images_of(images, labels, split):
    x, y = idx(images), idx(labels)
    if x.shape[1:] != (LINE, LINE) or len(x) != len(y):
        sys.exit("an idx pair that is not images of 28 lines of 28 and their labels")
    return [(f"mnist-{split}-{k:05d}-digit{int(d)}", image.reshape(-1), int(d)) for k, (image, d) in enumerate(zip(x, y))]


def image_first(k, r):
    """Whether the k-th image of its file is written before its name on pass r."""
    return (k + r) % 2 == 0


def document(samples, digit, cuts, octets, first, marked=False):
    body = np.asarray(octets, dtype=np.uint8)[np.searchsorted(np.asarray(cuts, dtype=np.int64), samples, side="right")].tobytes()
    name = str(digit).encode()
    if marked:
        rows = b"".join(body[k:k + LINE] + NL for k in range(0, len(body), LINE))
        return rows + name + NL if first else name + NL + rows
    return body + b"\n" + name + b"\n" if first else name + b"\n" + body + b"\n"


def write(out, train_images, train_labels, held_images, held_labels, name, held, passes=1, marked=False):
    octets = wave_passage.FREE_OCTETS
    train = images_of(train_images, train_labels, "train")
    kept = images_of(held_images, held_labels, "t10k")[:held]
    os.makedirs(out, exist_ok=True)
    if os.listdir(out):
        sys.exit(f"{out} holds files; a slice is written under a new or an empty directory")
    hist = np.zeros(wave_passage.PAST - wave_passage.LEAST, dtype=np.int64)
    for _, x, _ in train:
        hist += np.bincount(x.astype(np.int64) - wave_passage.LEAST, minlength=len(hist))
    cuts, total = wave_passage.cuts_of(hist, len(octets))
    chart = wave_passage.chart_rows(cuts, hist)
    with open(os.path.join(out, f"CHART_{name}.tsv"), "x") as f:
        f.write(wave_passage.CHART_HEAD)
        for r, (lo, hi, c) in enumerate(chart):
            f.write(f"{r}\t{octets[r]}\t{lo}\t{hi}\t{c}\n")
    roles = {}
    passed = [(*train[k], r, k) for r in range(passes) for k in Walk().order(len(train), r)]
    for stem, docs in (("DOCS", passed), ("HELD", [(i, x, d, 0, k) for k, (i, x, d) in enumerate(kept)])):
        ids_stem = "HELD_IDS" if stem == "HELD" else "IDS"
        sha, count, firsts = wave_passage.hashlib.sha256(), 0, 0
        with open(os.path.join(out, f"{stem}_{name}.bin"), "xb") as b, open(os.path.join(out, f"{stem}_{name}.tsv"), "x") as t, \
                open(os.path.join(out, f"{ids_stem}_{name}.txt"), "x") as ids:
            t.write(wave_passage.INDEX_HEAD)
            for k, (ident, x, d, r, at) in enumerate(docs):
                first = image_first(at, r)
                body = document(x, d, cuts, octets, first, marked)
                b.write(body)
                sha.update(body)
                t.write(f"{k}\t0\t{len(body)}\t1\t1\n")
                ids.write(ident + "\n")
                count += len(body)
                firsts += first
        roles[stem] = (len(docs), count, sha.hexdigest(), firsts)
    mass = np.asarray([c for _, _, c in chart], dtype=np.float64) / total
    with open(os.path.join(out, f"BOUNDARY_{name}.tsv"), "x") as f:
        f.write(f"line_samples\t{LINE}\nframe_samples\t{FRAME}\nsample_bits\t8\nlevels\t{len(octets)}\n")
        f.write(f"octets\t{','.join(format(o, '02X') for o in octets)}\npasses\t{passes}\n")
        if marked:
            f.write("row_mark\t0A\n")
        f.write(f"level_entropy_micronats\t{int(round(float(-(mass * np.log(mass)).sum()) * 1e6))}\n")
        for stem, label in (("DOCS", "train"), ("HELD", "held")):
            n, count, sha, firsts = roles[stem]
            f.write(f"{label}_documents\t{n}\n{label}_image_first\t{firsts}\n{label}_octets\t{count}\n{label}_sha256\t{sha}\n")
    print(f"RASTER_CHART levels={len(octets)} cuts={' '.join(map(str, cuts))}")
    for stem, label in (("DOCS", "train"), ("HELD", "held")):
        n, count, _, firsts = roles[stem]
        print(f"RASTER_ROLE {label} documents={n} image_first={firsts} octets={count}")
    print(wave_passage.STORE_HEAD, end="")
    for role, stem in (("train", "DOCS"), ("prefix", "DOCS"), ("held", "HELD")):
        n, count, sha, _ = roles[stem]
        print(f"{role}\t{name}\t0\t0\t{n}\t{n}\t{count}\t{count}\t{sha}")


def chart_of(slice_dir, name):
    return chart_at(os.path.join(slice_dir, f"CHART_{name}.tsv"))


def chart_at(path):
    rows = [line.split("\t") for line in open(path).read().rstrip("\n").split("\n")[1:]]
    level, middle = {}, {}
    for r, octet, lo, hi, _ in rows:
        lo, hi = max(int(lo), 0), min(int(hi), 256)
        level[int(octet)] = int(r)
        middle[int(r)] = (lo + hi - 1) / 2
    return level, middle


def framed(doc, level):
    """A document's image with its line's end: the image's octets and a line's end, or on a marked document its 28 marked rows (the
    last row's mark its end)."""
    span = FRAME + (LINE if len(doc) == FRAME + LINE + 2 else 1)
    return doc[:span] if doc[0] in level else doc[2:2 + span]


def samples_of(image, level):
    """An image's levels in raster order, its rows' marks and its end left out."""
    return np.asarray([level[o] for o in image if o in level], dtype=np.int64)


def held_of(slice_dir, name):
    """The held documents as (id, digit, the image's octets with its line's end), whichever their order."""
    level, _ = chart_of(slice_dir, name)
    body = open(os.path.join(slice_dir, f"HELD_{name}.bin"), "rb").read()
    ids = open(os.path.join(slice_dir, f"HELD_IDS_{name}.txt")).read().split()
    index = [line.split("\t") for line in open(os.path.join(slice_dir, f"HELD_{name}.tsv")).read().rstrip("\n").split("\n")[1:]]
    out, at = [], 0
    for ident, row in zip(ids, index):
        doc = body[at:at + int(row[2])]
        at += int(row[2])
        out.append((ident, int(ident.rsplit("digit", 1)[1]), framed(doc, level)))
    return out


def hexed(b):
    return "hex:" + b.hex()


def panel(slice_dir, name, out, shown=SHOWN):
    held = held_of(slice_dir, name)
    chosen, seen = [], {}
    for ident, d, image in held:
        if seen.get(d, 0) < 3:
            seen[d] = seen.get(d, 0) + 1
            chosen.append((ident, d, image))
    chosen += [h for h in held if h not in chosen][:max(0, FINISH_ROWS - len(chosen))]
    chosen = sorted(chosen[:FINISH_ROWS], key=lambda h: h[1])
    os.makedirs(out, exist_ok=True)
    marked = len(held[0][2]) == FRAME + LINE
    cut = shown + (shown // LINE if marked else 0)
    count = {}
    with open(os.path.join(out, f"panel_{name}_finish.tsv"), "x") as f:
        for ident, d, image in chosen:
            count[d] = count.get(d, 0) + 1
            f.write(f"{name}-finish:{d}:h{count[d] - 1}\t{hexed(image[:cut])}\t{hexed(image[cut:] + str(d).encode() + NL)}\n")
    with open(os.path.join(out, f"panel_{name}_name.tsv"), "x") as f:
        for k, (ident, d, image) in enumerate(held):
            f.write(f"{name}-name:{d}:h{k}\t{hexed(image)}\t{hexed(str(d).encode() + NL)}\n")
    drawn = {}
    with open(os.path.join(out, f"panel_{name}_draw.tsv"), "x") as f:
        for ident, d, image in held:
            if drawn.get(d, 0) < DRAW_A_DIGIT:
                drawn[d] = drawn.get(d, 0) + 1
        rows = sorted([(d, k) for d in range(10) for k in range(drawn.get(d, 0))])
        refs = {}
        for ident, d, image in held:
            refs.setdefault(d, []).append(image)
        for d, k in rows:
            f.write(f"{name}-draw:{d}:h{k}\t{hexed(str(d).encode() + NL)}\t{hexed(refs[d][k])}\n")
    means = class_means(slice_dir, name)
    with open(os.path.join(out, f"MEANS_{name}.tsv"), "x") as f:
        for d in range(10):
            f.write(f"{d}\t{' '.join(str(int(round(v))) for v in means[d])}\n")
    span = len(held[0][2])
    print(f"RASTER_PANEL finish={len(chosen)} (shown {shown}, write {span - cut + 2}) name={len(held)} (write 2) draw={len(rows)} (write {span})")


def class_means(slice_dir, name):
    """A ruler's table: each digit's mean image over the training documents' first pass (the level's middle a sample), read from the
    slice itself; it measures which digit a write looks like, and no reader of the machine reads it."""
    level, middle = chart_of(slice_dir, name)
    mid = np.zeros(256)
    for o, r in level.items():
        mid[o] = middle[r]
    index = open(os.path.join(slice_dir, f"DOCS_{name}.tsv"))
    index.readline()
    ids = open(os.path.join(slice_dir, f"IDS_{name}.txt"))
    data = open(os.path.join(slice_dir, f"DOCS_{name}.bin"), "rb")
    sums, counts, seen = np.zeros((10, FRAME)), np.zeros(10), set()
    for row, ident in zip(index, ids):
        ident = ident.strip()
        doc = data.read(int(row.split("\t")[2]))
        if ident in seen:
            break
        seen.add(ident)
        image = np.frombuffer(bytes(o for o in framed(doc, level) if o in level), dtype=np.uint8)
        d = int(ident.rsplit("digit", 1)[1])
        sums[d] += mid[image]
        counts[d] += 1
    return sums / counts[:, None]


def means_at(path):
    return np.asarray([[float(v) for v in line.split("\t")[1].split()] for line in open(path).read().rstrip("\n").split("\n")])


def looks_like(image, means):
    """The digit whose mean image the write's samples correlate with most (the image padded with the background past its end)."""
    x = np.zeros(FRAME)
    x[:min(len(image), FRAME)] = image[:FRAME]
    x = x - x.mean()
    m = means - means.mean(axis=1, keepdims=True)
    return int(np.argmax(m @ x / (np.linalg.norm(m, axis=1) * (np.linalg.norm(x) or 1))))


def unhex(t):
    return bytes.fromhex(t[4:] if t.startswith("hex:") else t)


def split_image(octets, level):
    """The run of image octets at the start and what follows it."""
    k = 0
    while k < len(octets) and octets[k] in level:
        k += 1
    return np.asarray([level[o] for o in octets[:k]], dtype=np.int64), octets[k:]


def split_marked(octets, level):
    """The marked rows at the start, each filled with the background (level 0) to 28 samples or cut at 28 (a last row she left
    unmarked kept as written), what follows them, and the lengths of the rows as she wrote them."""
    rows, lengths, k = [], [], 0
    while k < len(octets) and octets[k] in level:
        j = k
        while j < len(octets) and octets[j] in level:
            j += 1
        row = [level[o] for o in octets[k:j]]
        lengths.append(len(row))
        if j < len(octets) and octets[j:j + 1] == NL:
            rows.append((row + [0] * LINE)[:LINE])
            k = j + 1
        else:
            rows.append(row[:LINE])
            k = j
            break
    return np.asarray([v for r in rows for v in r], dtype=np.int64), octets[k:], lengths


def is_marked(prompt, reference, level):
    """A row of a marked panel: a line's end after the first 28 image octets of its prompt or its reference."""
    return any(x[LINE:LINE + 1] == NL and all(o in level for o in x[:LINE]) for x in (prompt, reference))


def measures(whole, start, level_count, middle):
    """The measures of `whole[start:]` read in place, the image's lines counted from its first sample."""
    n = len(whole) - start
    if n <= 0:
        return dict(n=0)
    inten = np.asarray([middle[v] for v in whole], dtype=np.float64)
    ink = inten >= 127.5
    at = np.arange(start, len(whole))
    under = born = same = 0
    for k in at:
        above = k - LINE
        if above >= 0 and whole[k] == whole[above]:
            same += 1
        if not ink[k]:
            continue
        col = k % LINE
        near = [above + d for d in (-1, 0, 1) if above >= 0 and 0 <= col + d < LINE]
        under += any(ink[j] for j in near)
        wide = [above + d for d in (-2, -1, 0, 1, 2) if above >= 0 and 0 <= col + d < LINE]
        born += (not any(ink[j] for j in wide)) and not (col > 0 and ink[k - 1])
    grey = float(np.mean([(0 < v < level_count - 3) for v in whole[start:]]))
    inks = int(ink[at].sum())
    return dict(n=n, ink=float(ink[at].mean()), under=under / inks if inks else float("nan"), same=same / n, grey=grey, born=born)


def line_of(name, m, said=""):
    if m["n"] == 0:
        return f"  {name:<10} wrote no sample of the image{said}"
    return (f"  {name:<10} samples {m['n']:>4}  ink {m['ink']:.3f}  under {m['under']:.3f}  same {m['same']:.3f}  grey {m['grey']:.3f}"
            f"  born {m['born']:>3}{said}")


def named(rest):
    """The name written after an image: the text up to its second line's end, printable."""
    t = rest.split(b"\n")
    word = t[1] if len(t) > 1 and t[0] == b"" else t[0]
    return word.decode("utf-8", "replace")[:12]


def picture(rows, out):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    cols = 4
    lines = (len(rows) + cols - 1) // cols
    fig, ax = plt.subplots(lines, 2 * cols, figsize=(2 * cols * 1.25, lines * 1.45))
    ax = np.atleast_2d(ax)
    for a in ax.flat:
        a.axis("off")
    for k, (label, ref, wrote, shown, said) in enumerate(rows):
        r, c = divmod(k, cols)
        for j, (img, title) in enumerate(((ref, f"{label.split(':')[1]} real"), (wrote, f"her write{said}"))):
            canvas = np.full(FRAME, np.nan)
            canvas[:min(len(img), FRAME)] = img[:FRAME]
            a = ax[r, 2 * c + j]
            a.imshow(canvas.reshape(LINE, LINE), cmap="gray", vmin=0, vmax=255, interpolation="nearest")
            if j == 1 and shown:
                a.axhline(shown / LINE - 0.5, color="red", lw=0.8)
            if j == 1 and len(img) < FRAME:
                a.text(0, 27, f"stops at {len(img)}", color="orange", fontsize=6)
            a.set_title(title, fontsize=7)
    fig.tight_layout()
    fig.savefig(out, dpi=110)


def read(chart, paths, png, means_path=None):
    level, middle = chart_at(chart)
    means = means_at(means_path) if means_path else None
    count = len(middle)
    pictures = []
    for path in paths:
        print(f"== {path}")
        totals = {"her write": [], "reference": []}
        names = [0, 0, 0]  # rows, her digit the image's, her write a digit
        looks = [0, 0, 0]  # rows, her image looks like its digit, the reference does (the ruler's own reading)
        marks = [0, 0]  # her marked rows, those 28 samples long
        for line in open(path).read().rstrip("\n").split("\n"):
            label, prompt, written, reference = line.split("\t")[:4]
            kind, digit = label.split(":")[0].rsplit("-", 1)[1], label.split(":")[1]
            p, w, r = unhex(prompt), unhex(written), unhex(reference)
            if kind == "name":
                said = named(b"\n" + w)
                names[0] += 1
                names[1] += said == digit
                names[2] += said.isdigit()
                print(f"{label}  wrote {said!r}")
                continue
            if is_marked(p, r, level):
                pl = split_marked(p, level)[0] if kind == "finish" else np.zeros(0, dtype=np.int64)
                wl, w_rest, lengths = split_marked(w, level)
                rl = split_marked(r, level)[0]
                marks[0] += len(lengths)
                marks[1] += sum(n == LINE for n in lengths)
            else:
                pl, _ = split_image(p, level) if kind == "finish" else (np.zeros(0, dtype=np.int64), b"")
                wl, w_rest = split_image(w, level)
                rl, _ = split_image(r, level)
            mine, real = np.concatenate([pl, wl]), np.concatenate([pl, rl])
            said = f" then {named(w_rest)!r}" if w_rest else ""
            if means is not None:
                seen_as = (looks_like(np.asarray([middle[v] for v in mine]), means), looks_like(np.asarray([middle[v] for v in real]), means))
                looks[0] += 1
                looks[1] += str(seen_as[0]) == digit
                looks[2] += str(seen_as[1]) == digit
                said += f"  looks like {seen_as[0]} (the reference: {seen_as[1]})"
            print(label)
            for name, whole in (("her write", mine), ("reference", real)):
                m = measures(whole, len(pl), count, middle)
                totals[name].append(m)
                print(line_of(name, m, said if name == "her write" else ""))
            pictures.append((label, np.asarray([middle[v] for v in real]), np.asarray([middle[v] for v in mine]), len(pl),
                             f" {named(w_rest)!r}" if w_rest else ""))
        if names[0]:
            print(f"NAMES rows {names[0]}  her digit the image's {names[1]}  wrote a digit {names[2]}")
        if marks[0]:
            print(f"ROWS her rows {marks[0]}  28 samples long {marks[1]}")
        if looks[0]:
            print(f"LOOKS rows {looks[0]}  her image looks like its digit {looks[1]}  the reference does {looks[2]} (the ruler's nearest mean)")
        for name, ms in totals.items():
            got = [m for m in ms if m["n"]]
            if got:
                mean = {k: float(np.nanmean([m[k] for m in got])) for k in ("n", "ink", "under", "same", "grey", "born")}
                print(f"MEAN {name:<10} rows {len(got)}/{len(ms)}  samples {mean['n']:.0f}  ink {mean['ink']:.3f}  under {mean['under']:.3f}"
                      f"  same {mean['same']:.3f}  grey {mean['grey']:.3f}  born {mean['born']:.1f}")
    if png and pictures:
        picture(pictures, png)
        print(f"RASTER_PICTURE {png}")


def plant(slice_dir, name):
    level, middle = chart_of(slice_dir, name)
    count = len(middle)
    apart_order = np.asarray(Walk().order(FRAME - SHOWN), dtype=np.int64)
    held = [samples_of(image, level) for _, _, image in held_of(slice_dir, name)]
    got = {"reference": [], "line above moved by one": [], "its own levels apart": []}
    for v in held:
        got["reference"].append(measures(v, SHOWN, count, middle))
        moved = v.copy()
        for k in range(SHOWN, FRAME):
            moved[k] = moved[k - LINE + (1 if k % LINE < LINE - 1 else 0)]
        got["line above moved by one"].append(measures(moved, SHOWN, count, middle))
        apart = v.copy()
        apart[SHOWN:] = v[SHOWN:][apart_order]
        got["its own levels apart"].append(measures(apart, SHOWN, count, middle))
    print(f"RASTER_PLANT held images {len(held)}, the bottom {FRAME - SHOWN} samples of each read after its top {SHOWN}")
    means = class_means(slice_dir, name)
    digits = [d for _, d, _ in held_of(slice_dir, name)]
    hits = sum(looks_like(np.asarray([middle[x] for x in v]), means) == d for v, d in zip(held, digits))
    top = sum(looks_like(np.concatenate([np.asarray([middle[x] for x in v[:SHOWN]]), np.zeros(FRAME - SHOWN)]), means) == d for v, d in zip(held, digits))
    print(f"  nearest mean (the ruler that says which digit a write looks like): the whole held image's own digit {hits} of {len(held)}, its top half alone {top}")
    for k, ms in got.items():
        print(f"  {k:<26} ink {np.mean([m['ink'] for m in ms]):.3f}  under {np.nanmean([m['under'] for m in ms]):.3f}"
              f"  same {np.mean([m['same'] for m in ms]):.3f}  grey {np.mean([m['grey'] for m in ms]):.3f}  born {np.mean([m['born'] for m in ms]):.1f}")


def main(argv):
    if len(argv) >= 8 and argv[0] == "write":
        rest, passes, marked = argv[8:], 1, False
        if "--marked" in rest:
            marked, rest = True, [a for a in rest if a != "--marked"]
        if rest[:1] == ["--passes"] and len(rest) == 2:
            passes = int(rest[1])
        elif rest:
            sys.exit(__doc__)
        write(argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], int(argv[7]), passes, marked)
    elif len(argv) in (4, 5) and argv[0] == "panel":
        panel(argv[1], argv[2], argv[3], *(int(v) for v in argv[4:]))
    elif len(argv) >= 3 and argv[0] == "read":
        rest, png, means = argv[2:], None, None
        if "--png" in rest:
            k = rest.index("--png")
            png, rest = rest[k + 1], rest[:k] + rest[k + 2:]
        if "--means" in rest:
            k = rest.index("--means")
            means, rest = rest[k + 1], rest[:k] + rest[k + 2:]
        read(argv[1], rest, png, means)
    elif len(argv) == 3 and argv[0] == "plant":
        plant(argv[1], argv[2])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
