#!/usr/bin/env python3
"""Her surprise as a field, part by part (a ruler; the lead, December 6). Reads the files `hnn live ... field=1` writes at a
checkpoint (DIR/held.tsv, reference.tsv, written.tsv, contacts.tsv: at every place each ring's code and the face's expected code in
2^-16 of a bit, the reach and the deepest contact with a site on the first ring) and tells each kind's surprise in its own geometry:
an image's pixels (background, stroke, an edge across, an edge down, the row's end), a wave's samples (rising, falling, held, turning),
text by the place in its word or number and by indent. For every part: how many places, how many bits, the bits past the face's own
expectation, each ring's share, and the depth and junction (the deepest contact holding the place) that carry it. Sums of whole bits
and shares of a part's own total; no figure is a mean over a line.
usage: field.py OUT.html TITLE DIR[,DIR...]   (several DIRs: one run's checkpoints, read side by side on the lap clock)
       field.py --tables DIR                    (the tables alone, as text)"""
import sys, collections, html, io, base64
from PIL import Image, ImageDraw

OCT = [0xC0, 0xC1, 0xF5, 0xF6, 0xF7, 0xF8, 0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF]
RAS = [0, 10, 33, 62, 96, 130, 164, 197, 224, 244, 252, 253, 255]
WAV = [-3000, -1700, -800, -370, -140, -40, 0, 36, 135, 357, 787, 1650, 3000]
ONE = 65536.0


def load(path):
    # a row is a run of places that rises from place 1; rows sharing a label (windows of one document) are told apart by their turn
    rows = collections.OrderedDict()
    seen = collections.Counter()
    key, last = None, None
    with open(path) as f:
        next(f)
        for l in f:
            a = l.rstrip('\n').split('\t')
            j = int(a[1])
            if a[0] != last or key is None or j <= rows[key][-1][0]:
                seen[a[0]] += 1
                key = a[0] if seen[a[0]] == 1 else '%s#%d' % (a[0], seen[a[0]])
                last = a[0]
            c = (int(a[4]), int(a[5]), int(a[6]))
            e = (int(a[7]), int(a[8]), int(a[9]))
            rows.setdefault(key, []).append((j, int(a[2]), int(a[3]), c, e, int(a[10]), int(a[11])))
    return rows


def contacts(path):
    out = {}
    with open(path) as f:
        next(f)
        for l in f:
            a = l.rstrip('\n').split('\t')
            out[int(a[0])] = a[6]
    return out


def kind_of(label):
    p = label.split('#')[0].split(':')
    return p[1] if p[0] in ('store', 'persist') else p[0] + ':' + p[1]


def lvl(o):
    return OCT.index(o) if o in OCT else None


def classes(kind, octs):
    """Each place's part in its kind's own geometry. `octs[j]` for j >= 1 (place 0 is the row's start)."""
    n = len(octs)
    out: list = [None] * n
    if kind == 'raster':
        x = 0
        xs = [0] * n
        for j in range(n):
            xs[j] = x
            x = 0 if octs[j] == 0x0A else x + 1
        for j in range(1, n):
            o = octs[j]
            if o == 0x0A:
                out[j] = 'row end'
                continue
            v = lvl(o)
            if v is None:
                out[j] = 'no pixel'
                continue
            left = lvl(octs[j - 1]) if xs[j] > 0 else None
            up = lvl(octs[j - 29]) if j >= 29 and xs[j - 29] == xs[j] else None
            if v == 0 and left in (0, None) and up in (0, None):
                out[j] = 'background'
            elif left is not None and left != v:
                out[j] = 'edge across, the row above the same' if up == v else 'edge across, the row above not'
            elif up is not None and up != v:
                out[j] = 'edge down'
            else:
                out[j] = 'stroke inside'
        return out
    if kind == 'wave':
        prev_slope = 0
        for j in range(1, n):
            a, b = lvl(octs[j - 1]), lvl(octs[j])
            if a is None or b is None:
                out[j] = 'no sample'
                continue
            s = b - a
            if s == 0:
                out[j] = 'held'
            elif prev_slope != 0 and (s > 0) != (prev_slope > 0):
                out[j] = 'turning'
            else:
                out[j] = 'rising' if s > 0 else 'falling'
            if s != 0:
                prev_slope = s
        return out
    # text, code, Lean, terrain, worlds: the place in its word or number, indent, separators
    run_kind, run = None, 0
    line_blank = True
    for j in range(n):
        o = octs[j]
        letter = (0x41 <= o <= 0x5A) or (0x61 <= o <= 0x7A) or o >= 0x80
        digit = 0x30 <= o <= 0x39
        k = 'w' if letter else 'd' if digit else None
        if k is not None and k == run_kind:
            run += 1
        elif k is not None:
            run_kind, run = k, 1
        else:
            run_kind, run = None, 0
        if j >= 1:
            if o == 0x0A:
                out[j] = 'newline'
            elif o in (0x20, 0x09):
                out[j] = 'indent' if line_blank else 'space'
            elif k == 'w':
                out[j] = 'word 1st' if run == 1 else 'word 2nd' if run == 2 else 'word 3rd' if run == 3 else 'word 4th-6th' if run <= 6 else 'word 7th on'
            elif k == 'd':
                out[j] = 'number 1st' if run == 1 else 'number 2nd on'
            else:
                out[j] = 'symbol'
        if o == 0x0A:
            line_blank = True
        elif o not in (0x20, 0x09):
            line_blank = False
    return out


ORDER = ['background', 'stroke inside', 'edge across, the row above the same', 'edge across, the row above not', 'edge down', 'row end', 'no pixel',
         'rising', 'falling', 'held', 'turning', 'no sample',
         'word 1st', 'word 2nd', 'word 3rd', 'word 4th-6th', 'word 7th on', 'number 1st', 'number 2nd on', 'space', 'indent',
         'newline', 'symbol']


def octets_of(places):
    n = max(p[0] for p in places) + 1
    o = [0] * n
    for p in places:
        o[p[0]] = p[2]
    return o


def tables(rows, names, part_from=True):
    """By kind: each part's places, bits, bits past the face's expectation, ring shares; depth and junction over the kind."""
    by = collections.OrderedDict()
    for label, places in rows.items():
        kind = kind_of(label)
        octs = octets_of(places)
        cls = classes(kind, octs)
        k = by.setdefault(kind, {'part': collections.defaultdict(lambda: [0, 0, 0, 0, 0, 0]),
                                 'depth': collections.defaultdict(lambda: [0, 0]),
                                 'junction': collections.defaultdict(lambda: [0, 0]), 'rows': 0,
                                 'pj': collections.defaultdict(collections.Counter),
                                 'pd': collections.defaultdict(collections.Counter)})
        k['rows'] += 1
        for (j, frm, o, c, e, reach, deep) in places:
            if part_from and j < frm:
                continue
            bits = sum(c)
            ex = bits - sum(e)
            a = k['part'][cls[j] or 'start']
            a[0] += 1
            a[1] += bits
            a[2] += max(ex, 0)
            a[3] += c[0]
            a[4] += c[1]
            a[5] += c[2]
            d = k['depth'][reach]
            d[0] += 1
            d[1] += bits
            jname = names.get(deep, 'no contact holds it') if deep >= 0 else 'no contact holds it'
            jn = k['junction'][jname]
            jn[0] += 1
            jn[1] += bits
            k['pj'][cls[j] or 'start'][jname] += bits
            k['pd'][cls[j] or 'start'][reach] += bits
    return by


def pct(a, b):
    return '%d%%' % round(100 * a / b) if b else '-'


def text_tables(by):
    out = []
    for kind, k in by.items():
        P = sum(v[0] for v in k['part'].values())
        B = sum(v[1] for v in k['part'].values())
        X = sum(v[2] for v in k['part'].values())
        out.append('KIND %s rows=%d places=%d bits=%d past_expectation=%d' % (kind, k['rows'], P, round(B / ONE), round(X / ONE)))
        for name in ORDER + sorted(set(k['part']) - set(ORDER)):
            if name not in k['part']:
                continue
            v = k['part'][name]
            jt, jb = k['pj'][name].most_common(1)[0]
            dsum = sum(k['pd'][name].values())
            deep = sum(b for r, b in k['pd'][name].items() if r >= 12)
            out.append('  PART %-14s places %5s bits %5s past %5s | rings 5/7/9 %s %s %s | bits %d | at depth 12+ %s | top junction %s of its bits: %s' % (
                name, pct(v[0], P), pct(v[1], B), pct(v[2], X), pct(v[3], v[1]), pct(v[4], v[1]), pct(v[5], v[1]), round(v[1] / ONE),
                pct(deep, dsum), pct(jb, v[1]), jt))
        for r in sorted(k['depth']):
            v = k['depth'][r]
            out.append('  DEPTH %d sources  places %5s bits %5s' % (r, pct(v[0], P), pct(v[1], B)))
        for name, v in sorted(k['junction'].items(), key=lambda t: -t[1][1])[:8]:
            out.append('  JUNCTION %-40s places %5s bits %5s' % (name, pct(v[0], P), pct(v[1], B)))
    return '\n'.join(out)


def heat(v, top):
    t = max(0.0, min(1.0, v / top))
    return (255, int(255 - 200 * t), int(255 - 255 * t))


def png(img, scale):
    img = img.resize((img.width * scale, img.height * scale), Image.NEAREST)
    b = io.BytesIO()
    img.save(b, 'PNG')
    return '<img src="data:image/png;base64,%s">' % base64.b64encode(b.getvalue()).decode()


def raster_pictures(places, frm):
    octs = octets_of(places)
    at = {p[0]: p for p in places}
    grid, x, y = {}, 0, 0
    for j, o in enumerate(octs):
        if o == 0x0A:
            x, y = 0, y + 1
            continue
        grid[(x, y)] = j
        x += 1
    h = y + 1
    img = Image.new('RGB', (29, h), (60, 0, 60))
    hb = Image.new('RGB', (29, h), (255, 255, 255))
    hx = Image.new('RGB', (29, h), (255, 255, 255))
    for (x, y), j in grid.items():
        if x >= 29:
            continue
        v = lvl(octs[j])
        g = RAS[v] if v is not None else 128
        img.putpixel((x, y), (g, g, g) if j >= frm else (g // 2, g // 2, g // 2 + 60))
        if j in at:
            b = sum(at[j][3]) / ONE
            e = b - sum(at[j][4]) / ONE
            hb.putpixel((x, y), heat(b, 8))
            hx.putpixel((x, y), heat(e, 6) if e > 0 else (int(255 + 40 * max(e, -6)), int(255 + 40 * max(e, -6)), 255))
    return png(img, 7), png(hb, 7), png(hx, 7)


def wave_picture(places, frm, W=900, H=150):
    octs = octets_of(places)
    at = {p[0]: p for p in places}
    n = len(octs)
    img = Image.new('RGB', (W, H), (255, 255, 255))
    d = ImageDraw.Draw(img)
    for j in range(1, n):
        a, b = lvl(octs[j - 1]), lvl(octs[j])
        if a is None or b is None:
            continue
        y0 = int(H / 2 - WAV[a] / 3200 * H / 2)
        y1 = int(H / 2 - WAV[b] / 3200 * H / 2)
        x0, x1 = int((j - 1) * W / n), int(j * W / n)
        bits = sum(at[j][3]) / ONE if j in at else 0
        t = max(0.0, min(1.0, bits / 6))
        d.line([(x0, y0), (x1, y1)], fill=(int(255 * t), 0, int(200 * (1 - t))), width=3)
    xm = int(frm * W / n)
    d.line([(xm, 0), (xm, H)], fill=(0, 170, 0), width=3)
    b = io.BytesIO()
    img.save(b, 'PNG')
    return '<img src="data:image/png;base64,%s">' % base64.b64encode(b.getvalue()).decode()


def text_picture(places, frm, names, upto=420):
    out = []
    for (j, f, o, c, e, reach, deep) in places[:upto]:
        b = sum(c) / ONE
        ex = b - sum(e) / ONE
        r, g, bl = heat(b, 10)
        ch = '⏎\n' if o == 0x0A else bytes([o]).decode('latin-1') if 0x20 <= o < 0x7F else '·'
        tip = 'place %d: %.1f bits (expected %.1f), rings 5/7/9 %.1f/%.1f/%.1f, depth %d, junction %s' % (
            j, b, b - ex, c[0] / ONE, c[1] / ONE, c[2] / ONE, reach, names.get(deep, 'none') if deep >= 0 else 'none')
        style = 'background:rgb(%d,%d,%d)' % (r, g, bl) + (';border-bottom:2px solid #2a2' if j == frm else '')
        out.append('<span title="%s" style="%s">%s</span>' % (html.escape(tip), style, html.escape(ch)))
    return '<pre class=t>%s</pre>' % ''.join(out)


def page(out, title, dirs):
    names = contacts(dirs[-1] + '/contacts.tsv')
    o = ['<html><head><meta charset=utf-8><title>%s</title><style>body{font-family:sans-serif;max-width:1250px;margin:auto}'
         'pre.t{white-space:pre-wrap;font-size:13px;line-height:1.5} table{border-collapse:collapse;font-size:12px;margin:6px 0}'
         'td,th{border:1px solid #ccc;padding:2px 6px;text-align:right} td:first-child{text-align:left} h2{border-top:2px solid #333;padding-top:6px}'
         '.k{color:#555;font-size:13px}</style></head><body><h1>%s</h1>' % (html.escape(title), html.escape(title))]
    o.append('<p class=k>Each place\'s surprise is the code of what arrived at her face, in bits, summed over the three rings of its '
             'word (5, 7, 9). Each table cuts one kind into the parts of its own geometry and gives, for every part, its share of the '
             'kind\'s places, its share of the kind\'s bits, and its share of the bits past her own expectation (the code over the '
             'face\'s expected code there); then the depth (sources of the deepest contact holding the place) and the junction (that '
             'contact) carrying the bits. Continuations only: the places after each prompt. Pictures: white is no surprise, red is 8 '
             'bits or more; in the expectation map red is surprise past what she expected and blue is less. Hover a letter for its '
             'reading.</p>')
    laps = [d.rstrip('/').rsplit('_', 1)[-1] for d in dirs]
    byl = [tables(load(d + '/reference.tsv'), contacts(d + '/contacts.tsv')) for d in dirs]
    refl = load(dirs[-1] + '/reference.tsv')
    wr = load(dirs[-1] + '/written.tsv')
    held = tables(load(dirs[-1] + '/held.tsv'), names, part_from=False)
    for kind in byl[-1]:
        k = byl[-1][kind]
        P = sum(v[0] for v in k['part'].values())
        B = sum(v[1] for v in k['part'].values())
        X = sum(v[2] for v in k['part'].values())
        o.append('<h2>%s</h2><p class=k>%d rows, %d places after the prompts, %d bits at lap %s, %d of them past her expectation.</p>' % (
            html.escape(kind), k['rows'], P, round(B / ONE), laps[-1], round(X / ONE)))
        o.append('<table><tr><th>part</th><th>places</th><th>bits</th><th>past expectation</th><th>ring 5</th><th>ring 7</th><th>ring 9</th>'
                 + ''.join('<th>bits at lap %s</th>' % l for l in laps) + '<th>its bits at depth 12+</th><th>the junction holding most of its bits</th></tr>')
        for name in ORDER + sorted(set(k['part']) - set(ORDER)):
            if name not in k['part']:
                continue
            v = k['part'][name]
            o.append('<tr><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td>%s</tr>' % (
                name, pct(v[0], P), pct(v[1], B), pct(v[2], X), pct(v[3], v[1]), pct(v[4], v[1]), pct(v[5], v[1]),
                ''.join('<td>%d</td>' % round(b[kind]['part'][name][1] / ONE) if kind in b and name in b[kind]['part'] else '<td>-</td>'
                        for b in byl)
                + '<td>%s</td><td>%s: %s</td>' % (
                    pct(sum(x for r, x in k['pd'][name].items() if r >= 12), sum(k['pd'][name].values())),
                    pct(k['pj'][name].most_common(1)[0][1], v[1]), html.escape(k['pj'][name].most_common(1)[0][0]))))
        o.append('</table><table><tr><th>depth</th><th>places</th><th>bits</th></tr>')
        for r in sorted(k['depth']):
            v = k['depth'][r]
            o.append('<tr><td>%d sources</td><td>%s</td><td>%s</td></tr>' % (r, pct(v[0], P), pct(v[1], B)))
        o.append('</table><table><tr><th>junction (deepest contact holding the place)</th><th>places</th><th>bits</th></tr>')
        for name, v in sorted(k['junction'].items(), key=lambda t: -t[1][1])[:8]:
            o.append('<tr><td>%s</td><td>%s</td><td>%s</td></tr>' % (html.escape(name), pct(v[0], P), pct(v[1], B)))
        o.append('</table>')
        labels = [l for l in refl if kind_of(l) == kind][:4]
        for l in labels:
            pl = refl[l]
            frm = pl[0][1]
            if kind == 'raster':
                a, b, c = raster_pictures(pl, frm)
                wa, wb, wc = raster_pictures(wr[l], frm) if l in wr else ('', '', '')
                o.append('<p>%s</p><div style="display:flex;gap:14px;align-items:flex-start;font-size:12px">'
                         '<div>the reference, prompt rows tinted<br>%s</div><div>its surprise<br>%s</div><div>past her expectation<br>%s</div>'
                         '<div>she wrote<br>%s</div><div>her own surprise<br>%s</div></div>' % (html.escape(l), a, b, c, wa, wb))
            elif kind == 'wave':
                o.append('<p>%s: the reference, coloured by its surprise (blue none, red 6 bits or more), prompt left of the green line<br>%s<br>'
                         'she wrote, coloured by her own surprise<br>%s</p>' % (html.escape(l), wave_picture(pl, frm),
                                                                                 wave_picture(wr[l], frm) if l in wr else ''))
            else:
                o.append('<p>%s: the reference (the continuation starts at the green line)</p>%s' % (html.escape(l), text_picture(pl, frm, names)))
                if l in wr:
                    o.append('<p>she wrote, coloured by her own surprise at what she drew</p>%s' % text_picture(wr[l], frm, names))
    o.append('<h2>The held rows (text kinds, every place)</h2><pre>%s</pre>' % html.escape(text_tables(held)))
    o.append('</body></html>')
    open(out, 'w').write('\n'.join(o))


def compare(out, title, a_dirs, b_dirs, a_name, b_name):
    """Two arms, each its runs, part by part: each run's bits in every part of every kind (the panel's continuations and the held
    rows), so a part where the arms part by more than either arm's own runs part is read as the change's place."""
    runs = [(a_name, d) for d in a_dirs] + [(b_name, d) for d in b_dirs]
    got = []
    for name, d in runs:
        names = contacts(d + '/contacts.tsv')
        t = tables(load(d + '/reference.tsv'), names)
        for kind, k in tables(load(d + '/held.tsv'), names, part_from=False).items():
            t['held ' + kind] = k
        got.append(t)
    o = ['<html><head><meta charset=utf-8><title>%s</title><style>body{font-family:sans-serif;max-width:1250px;margin:auto}'
         'table{border-collapse:collapse;font-size:12px} td,th{border:1px solid #ccc;padding:2px 6px;text-align:right}'
         'td:first-child,td:nth-child(2){text-align:left} .p{background:#fde0dc} .n{background:#dcebfd}</style></head><body><h1>%s</h1>'
         % (html.escape(title), html.escape(title))]
    o.append('<p>Bits in each part of each kind, run by run. A part is marked where the two arms part by more than the runs of either arm '
             'part among themselves: red where %s carries more bits there, blue where it carries fewer. Parts under 5%% of their kind\'s '
             'bits are left out.</p>' % html.escape(a_name))
    o.append('<table><tr><th>kind</th><th>part</th>' + ''.join('<th>%s run %d</th>' % (html.escape(n), i + 1) for i, (n, _) in enumerate(runs))
             + '<th>%s less %s</th><th>runs part by</th></tr>' % (html.escape(a_name), html.escape(b_name)))
    lines = []
    for kind in got[0]:
        B = sum(v[1] for v in got[0][kind]['part'].values())
        for name in ORDER + sorted(set(got[0][kind]['part']) - set(ORDER)):
            if name not in got[0][kind]['part'] or got[0][kind]['part'][name][1] < 0.05 * B:
                continue
            vals = [round(g[kind]['part'][name][1] / ONE) if kind in g and name in g[kind]['part'] else 0 for g in got]
            a, b = vals[:len(a_dirs)], vals[len(a_dirs):]
            gap = sum(a) / len(a) - sum(b) / len(b)
            spread = max(max(a) - min(a), max(b) - min(b))
            cls = ' class=p' if gap > spread else ' class=n' if -gap > spread else ''
            lines.append('%s\t%s\t%s\t%d\t%d' % (kind, name, '\t'.join(map(str, vals)), round(gap), spread))
            o.append('<tr%s><td>%s</td><td>%s</td>%s<td>%+d</td><td>%d</td></tr>' % (
                cls, html.escape(kind), html.escape(name), ''.join('<td>%d</td>' % v for v in vals), round(gap), spread))
    o.append('</table></body></html>')
    open(out, 'w').write('\n'.join(o))
    return lines


if __name__ == '__main__':
    if sys.argv[1] == '--compare':
        # field.py --compare OUT.html TITLE NAME_A A1,A2 NAME_B B1,B2
        for l in compare(sys.argv[2], sys.argv[3], sys.argv[5].split(','), sys.argv[7].split(','), sys.argv[4], sys.argv[6]):
            print(l)
    elif sys.argv[1] == '--tables':
        d = sys.argv[2]
        names = contacts(d + '/contacts.tsv')
        for f in ('reference', 'held'):
            print('== %s' % f)
            print(text_tables(tables(load('%s/%s.tsv' % (d, f)), names, part_from=(f != 'held'))))
    else:
        page(sys.argv[1], sys.argv[2], sys.argv[3].split(','))
