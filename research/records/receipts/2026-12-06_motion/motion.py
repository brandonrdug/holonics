#!/usr/bin/env python3
"""Her field as motion, every kind in its own lattice (a ruler; the lead, December 6). Reads what `hnn live ... field=1` writes at
its checkpoints (RUN/field_LAP/reference.tsv, written.tsv, held.tsv, contacts.tsv, and where the binary writes them
reference_motion.tsv and written_motion.tsv) and draws one page on a black ground, every figure written on its picture:

  the writes    every kind of the panel, her write beside the true one, whole: language, code, Lean, the acts, the arithmetic
                terrains and worked worlds, the sequence terrains (copy, reverse, close), images and sound
  motion        at every place, the store each holder reads is a site its sources key; the place before it in the row whose
                context keyed the same site charged it. An arc runs from that earlier place to the place that reads it, drawn for
                the place's holder that sheds the most code from it (its own flow), coloured by the holder's frame (how far back
                it reads), dashed where the frame holds the locked delay ring; bright where the unit the store took repeats at
                the reading place, faint where it does not. Arcs that cross are serial order (a copy), arcs that nest are a
                stack (a reversal, a bracket)
  the measures  news (the code past her face's expectation) as each cell's ground, tension (her stores pulling against each
                other) as the bar above it, power and loudness on the images and the sound
  her units     the true text cut where her news peaks (the rule her particles close by), each unit underlined in the colour of
                its code length; her alphabet and her vocabulary as code against count, and the units grouped by code length
  laps          her writes at each checkpoint of the run
  arms          founding's group credit beside the arm without it, run by run, part by part

Bits are 2^-16 fixed point summed and shown whole or to a tenth. usage:
  motion.py OUT TITLE RUN [ARMS]   RUN holds field_LAP dirs; ARMS is `NAME=RUNDIR,RUNDIR;NAME=...` (each with field_750) and a
                                    file `ARMS_LONG` beside OUT may give each run's long products as `RUNDIR<TAB>count`."""
import sys, os, collections, html, math, base64, io
import numpy as np
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '2026-12-05_level0_card'))
from field import classes, kind_of, lvl, RAS  # noqa: E402
from plate import load, contacts, lags, octets, spectrogram, wav_file, amp  # noqa: E402

ONE = 65536
BG, FG, DIM, FAINT = '#0b0b0b', '#e6e6e6', '#8a8a8a', '#3a3a3a'
NEWS, TENSION, FLOW, POWER, LOUD, OUT = '#ff4f86', '#ff9f1c', '#3fb6ff', '#ffe14d', '#4be08a', '#a98bff'
FRAMES = collections.OrderedDict([('own frequency', '#9a9a9a'), ('locked ring', '#c77dff'), ('lag 1', '#3f7bff'), ('lag 2', '#00c2c7'),
                                  ('lags 3-4', '#7ddc1f'), ('lags 5-6', '#ffd000'), ('lags 7-8', '#ff5e3a'), ('particles', '#ffffff'),
                                  ('navigator', '#ff8fd8')])
CLASS_RAMP = ['#2b2b2b', '#30406a', '#2f5fa6', '#1f86c9', '#18a7b5', '#3cbf7d', '#9fcf3a', '#e6c619', '#f59a1b', '#f0582a', '#e0207a']
LANGUAGE = ['books', 'theory', 'science', 'web', 'wikidata']
ARITH = ['terrain:sum', 'terrain:difference', 'terrain:product', 'world:unfolded-sum', 'world:unfolded-difference',
         'world:unfolded-product', 'world:unfolded-quotient', 'world:worked-product']
SEQ = ['terrain:copy', 'terrain:reverse', 'terrain:close']
FAMILIES = [('arithmetic', ARITH), ('copy, reverse and close', SEQ), ('code', ['code']), ('Lean', ['logic']), ('her acts', ['acts']),
            ('language', LANGUAGE), ('images', ['raster']), ('sound', ['wave'])]


def esc(s):
    return html.escape(str(s), quote=True)


def frame(mask):
    if mask >> 31 & 1:
        return 'navigator'
    if mask >> 25 & 0x3F:
        return 'particles'
    ls = lags(mask)
    if not ls:
        return 'locked ring' if mask >> 24 & 1 else 'own frequency'
    m = max(ls)
    return 'lag 1' if m == 1 else 'lag 2' if m == 2 else 'lags 3-4' if m <= 4 else 'lags 5-6' if m <= 6 else 'lags 7-8'


def load_motion(path):
    """Each row (keyed as `load` keys it) as place -> [(contact, site, flow)]."""
    rows = collections.OrderedDict()
    if not os.path.exists(path):
        return rows
    seen = collections.Counter()
    key, last, lastj = None, None, 0
    with open(path) as f:
        next(f)
        for l in f:
            a = l.rstrip('\n').split('\t')
            j = int(a[1])
            if a[0] != last or key is None or j <= lastj:
                seen[a[0]] += 1
                key = a[0] if seen[a[0]] == 1 else '%s#%d' % (a[0], seen[a[0]])
                last = a[0]
            lastj = j
            h = []
            for t in a[2].split():
                c, s, fl = t.split(':')
                h.append((int(c), int(s), int(fl)))
            rows.setdefault(key, {})[j] = h
    return rows


def news_of(p):
    return p[3] - p[4]


def cuts(row):
    """The places her news peaks at (a unit opens there): above the place before, not below the place after."""
    out = []
    for i in range(1, len(row) - 1):
        a, b, c = news_of(row[i - 1]), news_of(row[i]), news_of(row[i + 1])
        if b > a and b >= c:
            out.append(row[i][0])
    return out


def units_of(row):
    """The row's units between her news peaks: (first place, last place, octets, code)."""
    cs = set(cuts(row))
    out, cur = [], []
    for p in row:
        if p[0] in cs and cur:
            out.append(cur)
            cur = []
        cur.append(p)
    if cur:
        out.append(cur)
    return [(u[0][0], u[-1][0], bytes(p[2] for p in u), sum(p[3] for p in u)) for u in out]


def arcs_of(row, mo, cons, octs):
    """Each place's strongest motion: the earlier place of the row whose context keyed the same site for the holder that sheds the most
    code there. (from, to, contact, flow at the charging place, the unit repeats)."""
    last = {}
    flow_at = {}
    out = []
    for p in row:
        j = p[0]
        hs = mo.get(j, [])
        best = None
        for c, s, fl in hs:
            k = (c, s)
            if c in cons and cons[c][0] == 0:
                continue  # the root keys no source: its one site joins every place to the one before
            if k in last:
                src = last[k]
                f0 = flow_at.get((c, src), 0)
                if best is None or f0 > best[3]:
                    best = (src, j, c, f0, octs[src] == octs[j])
        for c, s, fl in hs:
            last[(c, s)] = j
            flow_at[(c, j)] = fl
        if best is not None and best[3] > 0:
            out.append(best)
    return out


def crossings(arcs, least=3):
    """Pairs of arcs of span at least `least`: crossing (a < c < b < d) and nested (a < c < d < b)."""
    a = sorted((x[0], x[1]) for x in arcs if x[1] - x[0] >= least)
    cross = nest = 0
    for i in range(len(a)):
        s1, e1 = a[i]
        for k in range(i + 1, len(a)):
            s2, e2 = a[k]
            if s2 >= e1:
                break
            if s2 > s1:
                if e2 > e1:
                    cross += 1
                elif e2 < e1:
                    nest += 1
    return cross, nest


def glyph(o):
    if o == 0x0A:
        return '↵'
    if o == 0x09:
        return '→'
    if 0x21 <= o < 0x7F:
        return chr(o)
    if o == 0x20:
        return ' '
    return '·'


def show(bs, n=40):
    s = ''.join('␣' if b == 0x20 else '↵' if b == 0x0A else chr(b) if 0x21 <= b < 0x7F else '·' for b in bs)
    return s if len(s) <= n else s[:n - 1] + '…'


def bits(x):
    return x / ONE


def class_colour(b):
    """A unit's code length in whole bits, on one ramp: 0 to 20 bits and beyond."""
    i = min(len(CLASS_RAMP) - 1, int(b / 2))
    return CLASS_RAMP[i]


def lcs_run(a, b):
    """The longest run of `a` found anywhere in `b` (a copy's length)."""
    best = 0
    prev = [0] * (len(b) + 1)
    for x in a:
        cur = [0] * (len(b) + 1)
        for k, y in enumerate(b):
            if x == y:
                cur[k + 1] = prev[k] + 1
                if cur[k + 1] > best:
                    best = cur[k + 1]
        prev = cur
    return best


def mix(c, t):
    """Colour `c` at strength t over the ground."""
    t = max(0.0, min(1.0, t))
    g = (11, 11, 11)
    c = tuple(int(c[i:i + 2], 16) for i in (1, 3, 5))
    return '#%02x%02x%02x' % tuple(int(a + (b - a) * t) for a, b in zip(g, c))


def top(vals, q=0.97):
    v = sorted(abs(x) for x in vals if x)
    return v[int(q * (len(v) - 1))] if v else 1


# ---------------------------------------------------------------- text, code, Lean, arithmetic: the row as it is laid out


CW, LH, COLS = 7.4, 30, 140


def layout(octs, cols=COLS):
    pos, x, y = {}, 0, 0
    for j in range(1, len(octs)):
        pos[j] = (x, y)
        if octs[j] == 0x0A or x + 1 >= cols:
            x, y = 0, y + 1
        else:
            x += 1
    return pos, y + 1


def arc_path(x1, y1, x2, y2):
    if abs(y1 - y2) < 1:
        h = min(LH * 0.9, 4 + abs(x2 - x1) * 0.22)
        return 'M%.1f %.1f C%.1f %.1f %.1f %.1f %.1f %.1f' % (x1, y1, x1, y1 - h, x2, y2 - h, x2, y2)
    return 'M%.1f %.1f C%.1f %.1f %.1f %.1f %.1f %.1f' % (x1, y1, x1 + (x2 - x1) * 0.3, y1 - LH * 0.4, x2 - (x2 - x1) * 0.3, y2 - LH * 0.4, x2, y2)


def text_svg(row, mo, cons, title, lines, frm=None, cols=COLS):
    """One row as laid out: news as each cell's ground, tension as the bar above, her units underlined in their code length's
    colour with the code written under each unit of two places or more, motion as arcs. `lines` are written at the top."""
    octs = octets(row)
    frm = row[0][1] if frm is None else frm
    pos, nl = layout(octs, cols)
    at = {p[0]: p for p in row}
    head = 16 * len(lines) + 6
    W = max(int(cols * CW + 16), 1100)
    H = head + nl * LH + 8
    nt = top([news_of(p) for p in row if p[0] >= frm] or [1])
    tt = top([p[6] for p in row if p[6] > 0] or [1])
    pw = {p[0]: news_of(p) * p[7] // ONE for p in row}
    pt = top(list(pw.values()) or [1])
    o = ['<svg class=plate viewBox="0 0 %d %d" width="%d" height="%d" xmlns="http://www.w3.org/2000/svg">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % BG]
    for i, (txt, col) in enumerate(lines):
        o.append('<text x="8" y="%d" fill="%s" font-size="12" font-family="monospace">%s</text>' % (14 + 16 * i, col, txt))
    X = lambda j: 8 + pos[j][0] * CW  # noqa: E731
    Y = lambda j: head + pos[j][1] * LH  # noqa: E731
    for j, p in at.items():
        if j not in pos:
            continue
        x, y = X(j), Y(j)
        n = news_of(p)
        if n > 0:
            o.append('<rect x="%.1f" y="%d" width="%.1f" height="15" fill="%s"/>' % (x, y + 6, CW, mix(NEWS, 0.12 + 0.6 * min(1.0, n / nt))))
        if p[6] > 0:
            h = max(1, int(5 * min(1, p[6] / tt)))
            o.append('<rect x="%.1f" y="%d" width="%.1f" height="%d" fill="%s"/>' % (x, y + 6 - h, CW - 0.6, h, TENSION))
        hs = mo.get(j) if mo else None
        if hs:
            c, _s, f = max(hs, key=lambda h_: h_[2])
            if f > 0 and c in cons:
                o.append('<rect x="%.1f" y="%d" width="%.1f" height="2" fill="%s"/>' % (x, y + 6, CW, FRAMES[frame(cons[c][0])]))
        if pw[j]:
            o.append('<rect x="%.1f" y="%d" width="%.1f" height="2" fill="%s"/>' % (
                x, y + 20, CW, mix(POWER if pw[j] > 0 else OUT, 0.25 + 0.75 * min(1.0, abs(pw[j]) / pt))))
        col = FG if j >= frm else '#a8a8a8'
        o.append('<text x="%.1f" y="%d" fill="%s" font-size="12" font-family="monospace">%s</text>' % (x + 0.6, y + 17, col, esc(glyph(octs[j]))))
    for (a, b, s, code) in units_of(row):
        if a not in pos or b not in pos:
            continue
        cb = code / ONE
        if pos[a][1] == pos[b][1]:
            x1, x2, y = X(a) + 1, X(b) + CW - 1, Y(a) + 22
            o.append('<rect x="%.1f" y="%d" width="%.1f" height="3" fill="%s"/>' % (x1, y, max(1, x2 - x1), class_colour(cb)))
            if b > a:
                o.append('<text x="%.1f" y="%d" fill="%s" font-size="7" font-family="monospace">%d</text>' % (x1, y + 9, DIM, round(cb)))
        else:
            for j in range(a, b + 1):
                if j in pos:
                    o.append('<rect x="%.1f" y="%d" width="%.1f" height="3" fill="%s"/>' % (X(j), Y(j) + 22, CW, class_colour(cb)))
    for (a, b, c, f0, rep) in arcs_of(row, mo, cons, octs) if mo else []:
        if a not in pos or b not in pos or b - a < 3:
            continue
        fr = frame(cons[c][0]) if c in cons else 'own frequency'
        dash = ' stroke-dasharray="3 2"' if c in cons and cons[c][0] >> 24 & 1 else ''
        w = 0.5 + 2.0 * min(1.0, f0 / (4 * ONE))
        o.append('<path d="%s" fill="none" stroke="%s" stroke-opacity="%.2f" stroke-width="%.2f"%s/>' % (
            arc_path(X(a) + CW / 2, Y(a) + 6, X(b) + CW / 2, Y(b) + 6), FRAMES[fr], 0.8 if rep else 0.14, w, dash))
    o.append('</svg>')
    return ''.join(o)


def motion_line(row, mo, cons):
    if not mo:
        return None
    octs = octets(row)
    ar = arcs_of(row, mo, cons, octs)
    if not ar:
        return None
    rep = sum(1 for x in ar if x[4])
    cr, ne = crossings(ar)
    by = collections.Counter(frame(cons[x[2]][0]) if x[2] in cons else 'own frequency' for x in ar)
    long = [x for x in ar if x[1] - x[0] >= 8]
    lrep = sum(1 for x in long if x[4])
    fr = ' '.join('<tspan fill="%s">%s %d</tspan>' % (FRAMES[k], esc(k), by[k]) for k in FRAMES if by[k])
    return [('motion: %d arcs, the unit repeats on %d%% · %d reach 8 places or more (%d%% repeat) · %d crossing pairs, %d nested'
             % (len(ar), round(100 * rep / len(ar)), len(long), round(100 * lrep / len(long)) if long else 0, cr, ne), FG),
            ('arcs by the frame that carries them: ' + fr, FG)]


def code_line(row, frm):
    cont = [p for p in row if p[0] >= frm]
    b = sum(p[3] for p in cont) / ONE
    n = sum(max(news_of(p), 0) for p in cont) / ONE
    us = units_of(row)
    return ('<tspan fill="%s">code %.0f bits over %d places (%.2f a place)</tspan> · <tspan fill="%s">news %.0f bits</tspan> · '
            '<tspan fill="%s">tension bars above</tspan> · %d units at her news peaks, underlined by code length' % (
                FG, b, len(cont), b / max(1, len(cont)), NEWS, n, TENSION, len(us)), DIM)


def answer(octs, frm):
    s = bytes(octs[frm:])
    k = s.find(b'\n', 1 if s[:1] == b'\n' else 0)
    return s if k < 0 else s[:k]


def arith_answer(ref_octs, her_octs, frm):
    """The true answer runs to the row's end; hers is the same number of lines from the prompt's end."""
    t = bytes(ref_octs[frm:])
    lines = t.count(b'\n') + 1
    h = bytes(her_octs[frm:])
    parts = h.split(b'\n')
    return t, b'\n'.join(parts[:lines])


# ---------------------------------------------------------------- images: the 28 by 28 lattice


def grid_of(octs):
    g, x, y = {}, 0, 0
    for j, o in enumerate(octs):
        if j == 0:
            continue
        if o == 0x0A:
            x, y = 0, y + 1
            continue
        g[j] = (x, y)
        x += 1
    return g, y + 1


def png_uri(img, k):
    img = img.resize((img.width * k, img.height * k), Image.Resampling.NEAREST)
    b = io.BytesIO()
    img.save(b, 'PNG')
    return 'data:image/png;base64,' + base64.b64encode(b.getvalue()).decode()


def raster_svg(ref, wri, mo, cons, title):
    octs, wo = octets(ref), octets(wri)
    frm = ref[0][1]
    g, h = grid_of(octs)
    gw, hw = grid_of(wo)
    w = 28
    k = 7
    at = {p[0]: p for p in ref}
    cls = classes('raster', octs)

    def pic(fn, hh=h):
        img = Image.new('RGB', (w, hh), (11, 11, 11))
        fn(img)
        return png_uri(img, k)

    def ink(octs_, gg):
        def f(img):
            for j, (x, y) in gg.items():
                v = lvl(octs_[j]) if x < w else None
                if v is not None:
                    c = RAS[v]
                    img.putpixel((x, y), (c, c, c) if j >= frm else (c // 3 + 14, c // 3 + 24, c // 3 + 44))
        return f

    def meas(key, colr, neg=None):
        vals = {}
        for j, p in at.items():
            n = news_of(p)
            vals[j] = n if key == 'news' else p[6] if key == 'tension' else n * p[7] // ONE if key == 'power' else p[8]
        sc = top(list(vals.values()))
        if key == 'loud':
            sc = math.log1p(sc)

        def f(img):
            for j, (x, y) in g.items():
                if x < w and j in vals:
                    v = vals[j]
                    t = math.log1p(max(v, 0)) / sc if key == 'loud' else abs(v) / sc
                    c = neg if (v < 0 and neg) else colr
                    if v < 0 and not neg:
                        continue
                    rgb = tuple(int(c[i:i + 2], 16) for i in (1, 3, 5))
                    t = max(0.0, min(1.0, t))
                    img.putpixel((x, y), tuple(int(11 + (a - 11) * t) for a in rgb))
        return f, vals

    def share(vals, part):
        pos = {j: max(v, 0) for j, v in vals.items() if j >= frm}
        tot = sum(pos.values()) or 1
        places = [j for j in pos if cls[j] == part]
        return round(100 * len(places) / max(1, len(pos))), round(100 * sum(pos[j] for j in places) / tot)

    panels = []
    lit_t = sum(1 for j in g if j >= frm and lvl(octs[j]) not in (None, 0))
    lit_h = sum(1 for j in gw if j >= frm and lvl(wo[j]) not in (None, 0))
    rows_h = sum(1 for j in range(frm, len(wo)) if wo[j] == 0x0A)
    rows_t = sum(1 for j in range(frm, len(octs)) if octs[j] == 0x0A)
    lens, run_ = [], 0
    for j in range(frm, len(wo)):
        if wo[j] == 0x0A:
            lens.append(run_)
            run_ = 0
        else:
            run_ += 1
    lens.append(run_)
    wrapped = {}
    x_, y_ = 0, 0
    for j in range(1, len(wo)):
        if j == frm and x_:
            pass
        if wo[j] == 0x0A and j < frm:
            x_, y_ = 0, y_ + 1
            continue
        if wo[j] == 0x0A:
            continue
        wrapped[j] = (x_, y_)
        x_ += 1
        if x_ >= w:
            x_, y_ = 0, y_ + 1
    hwr = y_ + 1
    panels.append(('the true image', pic(ink(octs, g)), ['%d lit pixels past the prompt' % lit_t, 'over %d rows' % rows_t], FG, h))
    panels.append(('her write as she wrote it', pic(ink(wo, gw), max(h, hw)), ['%d lit pixels, %d rows' % (lit_h, rows_h),
                   'her rows run %s' % ', '.join(str(x) for x in lens[:6]), 'the true rows run 28'], NEWS, max(h, hw)))
    panels.append(('her pixels laid at 28', pic(ink(wo, wrapped), hwr), ['her line ends dropped,', 'her pixels in the true lattice'], NEWS, hwr))
    for key, name, colr, neg in (('news', 'news', NEWS, None), ('tension', 'tension', TENSION, None), ('power', 'power', POWER, OUT),
                                 ('loud', 'loudness', LOUD, None)):
        f, vals = meas(key, colr, neg)
        bp, bs = share(vals, 'background')
        sp, ss = share(vals, 'stroke inside')
        e = [share(vals, q) for q in ('edge across, the row above the same', 'edge across, the row above not', 'edge down')]
        ep, es = sum(x[0] for x in e), sum(x[1] for x in e)
        panels.append((name, pic(f), ['background %d%% of places: %d%%' % (bp, bs), 'edges %d%%: %d%%' % (ep, es),
                                       'inside strokes %d%%: %d%%' % (sp, ss)], colr, h))
    # motion on the lattice: from the pixel that charged the site to the pixel that reads it
    ar = arcs_of(ref, mo, cons, octs) if mo else []
    panels.append(('motion', pic(ink(octs, g)), [], FG, h))
    panels.insert(3, panels.pop())
    PW = w * k
    gap = 14
    head = 26
    foot = 64
    per = 4
    rows_ = [panels[i:i + per] for i in range(0, len(panels), per)]
    rh = [18 + max(p_[4] for p_ in r_) * k + foot for r_ in rows_]
    W = per * (PW + gap) + 8
    H = head + sum(rh)
    o = ['<svg class=plate viewBox="0 0 %d %d" width="%d" height="%d" xmlns="http://www.w3.org/2000/svg">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % BG,
         '<text x="8" y="16" fill="%s" font-size="13" font-family="monospace">%s</text>' % (FG, esc(title))]
    at_xy = {}
    for i, (name, uri, figs, colr, hh) in enumerate(panels):
        r_, c_ = divmod(i, per)
        x0 = 8 + c_ * (PW + gap)
        y0 = head + sum(rh[:r_])
        at_xy[name] = (x0, y0 + 18)
        o.append('<text x="%d" y="%d" fill="%s" font-size="12" font-family="monospace">%s</text>' % (x0, y0 + 12, colr, esc(name)))
        o.append('<image x="%d" y="%d" width="%d" height="%d" href="%s" style="image-rendering:pixelated"/>' % (x0, y0 + 18, PW, hh * k, uri))
        if name != 'motion':
            fy = y0 + 18 + frm // 29 * k
            o.append('<line x1="%d" y1="%d" x2="%d" y2="%d" stroke="%s" stroke-dasharray="2 2"/>' % (x0, fy, x0 + PW, fy, DIM))
        for m, t in enumerate(figs):
            o.append('<text x="%d" y="%d" fill="%s" font-size="10.5" font-family="monospace">%s</text>' % (
                x0, y0 + 18 + hh * k + 14 + 13 * m, colr, esc(t)))
    if ar:
        x0, y0 = at_xy['motion']
        for (a, b, c, f0, rep) in ar:
            if a not in g or b not in g or b - a < 2:
                continue
            (xa, ya), (xb, yb) = g[a], g[b]
            if xa >= w or xb >= w:
                continue
            fr = frame(cons[c][0]) if c in cons else 'own frequency'
            dash = ' stroke-dasharray="3 2"' if c in cons and cons[c][0] >> 24 & 1 else ''
            o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-opacity="%.2f" stroke-width="%.2f"%s/>' % (
                x0 + (xa + .5) * k, y0 + (ya + .5) * k, x0 + (xb + .5) * k, y0 + (yb + .5) * k, FRAMES[fr], 0.85 if rep else 0.25,
                0.6 + 1.6 * min(1.0, f0 / (4 * ONE)), dash))
            o.append('<circle cx="%.1f" cy="%.1f" r="1.6" fill="%s"/>' % (x0 + (xb + .5) * k, y0 + (yb + .5) * k, FRAMES[fr]))
        vert = sum(1 for (a, b, *_r) in ar if a in g and b in g and g[a][0] == g[b][0] and g[a][1] != g[b][1])
        horiz = sum(1 for (a, b, *_r) in ar if a in g and b in g and g[a][1] == g[b][1])
        rep = sum(1 for x in ar if x[4])
        for m, t in enumerate(['%d arcs, %d%% repeat' % (len(ar), round(100 * rep / len(ar))),
                               'in a row %d, down %d' % (horiz, vert), 'a dot: the reader;', 'next pixel arcs not drawn']):
            o.append('<text x="%d" y="%d" fill="%s" font-size="10.5" font-family="monospace">%s</text>' % (x0, y0 + h * k + 14 + 13 * m, FG, esc(t)))
    o.append('</svg>')
    return ''.join(o)


# ---------------------------------------------------------------- sound: the wave, its slope and its sum


def period(levels):
    """The lag of the wave's strongest repeat past its first fall below zero correlation, each lag's correlation read over its own
    overlap; with that correlation. (0, 0) where it never falls below zero or nothing repeats."""
    a = np.array([x for x in levels if x is not None], dtype=float)
    n = len(a)
    if n < 16:
        return 0, 0.0
    a = a - a.mean()
    if not a.any():
        return 0, 0.0
    def r(t):
        u, v = a[:n - t], a[t:]
        d = float(np.sqrt((u * u).sum() * (v * v).sum()))
        return float((u * v).sum()) / d if d else 0.0
    ac = [r(t) for t in range(n // 2)]
    z = next((t for t in range(1, n // 2) if ac[t] < 0), None)
    if z is None:
        return 0, 0.0
    t = max(range(z, n // 2), key=lambda t: ac[t])
    return (t, ac[t]) if ac[t] > 0 else (0, 0.0)


def cycles(levels):
    """The lengths between the wave's successive rises through its own middle level."""
    a = [x for x in levels if x is not None]
    if len(a) < 4:
        return []
    m = (max(a) + min(a)) / 2
    up = [j for j in range(1, len(a)) if a[j - 1] < m <= a[j]]
    return [up[i + 1] - up[i] for i in range(len(up) - 1)]


def wave_svg(ref, wri, mo, cons, title, out, name):
    octs, wo = octets(ref), octets(wri)
    frm = ref[0][1]
    n = max(len(octs), len(wo))
    W = 1100
    sx = (W - 16) / n
    lt = [lvl(o) for o in octs]
    lh = [lvl(o) for o in wo]
    at = {p[0]: p for p in ref}
    rows = []
    H0 = 44
    o = []

    def poly(ls, y0, hh, colr, f=lambda v: v, width=1.3, scale=6.0):
        pts = []
        for j, v in enumerate(ls):
            if j == 0 or v is None:
                continue
            pts.append('%.1f,%.1f' % (8 + j * sx, y0 + hh / 2 - f(v) / scale * (hh / 2 - 3)))
        return '<polyline points="%s" fill="none" stroke="%s" stroke-width="%.1f"/>' % (' '.join(pts), colr, width)

    y = H0
    # the wave, true and hers
    o.append('<rect x="%.1f" y="%d" width="%.1f" height="120" fill="#ffffff08"/>' % (8 + frm * sx, y, W - 16 - frm * sx))
    o.append(poly(lt, y, 120, FG, lambda v: v - 6))
    o.append(poly(lh, y, 120, NEWS, lambda v: v - 6))
    pt, ph = period(lt[frm:]), period(lh[frm:])
    ct, ch = cycles(lt[frm:]), cycles(lh[frm:])

    def rep(p):
        return 'every %d samples (correlation %.2f)' % p if p[0] else 'nowhere'
    o.append('<text x="8" y="%d" fill="%s" font-size="11" font-family="monospace">the wave: true in white, hers in pink · the true repeats '
             '%s, hers %s · cycles, true %s; hers %s</text>' % (y - 4, FG, rep(pt), rep(ph), ' '.join(map(str, ct[:8])) or 'none',
                                                                ' '.join(map(str, ch[:8])) or 'none'))
    ar = arcs_of(ref, mo, cons, octs) if mo else []
    y += 136
    if ar:
        o.append('<text x="8" y="%d" fill="%s" font-size="11" font-family="monospace">motion: each sample\'s store charged by an earlier '
                 'sample, the arc hanging from the earlier one to the later; bright where the sample repeats</text>' % (y - 4, FG))
        for (a, b, c, f0, rep) in ar:
            if b - a < 2:
                continue
            fr = frame(cons[c][0]) if c in cons else 'own frequency'
            x1, x2 = 8 + a * sx, 8 + b * sx
            hgt = min(62, 4 + (x2 - x1) * 0.25)
            o.append('<path d="M%.1f %d C%.1f %.1f %.1f %.1f %.1f %d" fill="none" stroke="%s" stroke-opacity="%.2f" stroke-width="0.8"/>' % (
                x1, y, x1, y + hgt, x2, y + hgt, x2, y, FRAMES[fr], 0.75 if rep else 0.15))
        y += 84
    # the slope: the first difference, true and hers
    d = lambda ls: [None if j == 0 or ls[j] is None or ls[j - 1] is None else ls[j] - ls[j - 1] for j in range(len(ls))]  # noqa: E731
    dt, dh = d(lt), d(lh)
    o.append('<text x="8" y="%d" fill="%s" font-size="11" font-family="monospace">its slope (each sample less the one before): true '
             'rises at %d and falls at %d samples past the prompt; hers rises at %d and falls at %d</text>' % (
                 y - 4, FG, sum(1 for v in dt[frm:] if v and v > 0), sum(1 for v in dt[frm:] if v and v < 0),
                 sum(1 for v in dh[frm:] if v and v > 0), sum(1 for v in dh[frm:] if v and v < 0)))
    o.append(poly(dt, y, 70, FG, scale=6.0))
    o.append(poly(dh, y, 70, NEWS, scale=6.0))
    y += 86
    # the sum: the running sum about the middle level, true and hers
    def run(ls):
        s, out_ = 0, []
        for v in ls:
            if v is not None:
                s += v - 6
            out_.append(s)
        return out_
    st, sh = run(lt), run(lh)
    m = max(1, max(abs(v) for v in st + sh))
    o.append('<text x="8" y="%d" fill="%s" font-size="11" font-family="monospace">its sum (the running sum about the middle level): '
             'true ends at %d, hers at %d</text>' % (y - 4, FG, st[-1], sh[-1]))
    o.append(poly(st, y, 70, FG, scale=m))
    o.append(poly(sh, y, 70, NEWS, scale=m))
    y += 86
    # the measures on the true read, a bar a sample
    for key, nm, colr in (('news', 'news', NEWS), ('tension', 'tension', TENSION), ('power', 'power', POWER), ('loud', 'loudness', LOUD)):
        vals = []
        for j in range(n):
            p = at.get(j)
            if p is None:
                vals.append(0)
                continue
            nw = news_of(p)
            vals.append(nw if key == 'news' else p[6] if key == 'tension' else nw * p[7] // ONE if key == 'power' else p[8])
        sc = top(vals)
        if key == 'loud':
            sc = math.log1p(sc)
        cls = classes('wave', octs)
        by = collections.defaultdict(int)
        tot = 0
        for j in range(frm, len(octs)):
            v = max(vals[j], 0)
            tot += v
            if cls[j]:
                by[cls[j]] += v
        sh_ = ' · '.join('%s %d%%' % (k, round(100 * v / (tot or 1))) for k, v in sorted(by.items(), key=lambda x: -x[1]))
        o.append('<text x="8" y="%d" fill="%s" font-size="11" font-family="monospace">%s on the true read: %s</text>' % (y - 3, colr, nm, esc(sh_)))
        for j, v in enumerate(vals):
            if not v:
                continue
            t = math.log1p(max(v, 0)) / sc if key == 'loud' else abs(v) / sc
            hh = max(1, int(22 * min(1.0, t)))
            c = (OUT if key == 'power' else '#56657f') if v < 0 else colr
            o.append('<rect x="%.1f" y="%d" width="%.1f" height="%d" fill="%s"/>' % (8 + j * sx, y + 22 - hh, max(sx - 0.3, 0.6), hh, c))
        y += 40
    if ar:
        rep = sum(1 for x in ar if x[4])
        spans = collections.Counter(b - a for a, b, *_r in ar)
        o.append('<text x="8" y="%d" fill="%s" font-size="11" font-family="monospace">motion over the wave: %d arcs, the sample repeats on '
                 '%d%%; the spans she reads back most: %s</text>' % (y, FG, len(ar), round(100 * rep / len(ar)),
                                                                     ', '.join('%d (%d)' % kv for kv in spans.most_common(5))))
        y += 16
    H = y + 6
    svg = ('<svg class=plate viewBox="0 0 %d %d" width="%d" height="%d" xmlns="http://www.w3.org/2000/svg"><rect width="100%%" height="100%%" '
           'fill="%s"/><text x="8" y="14" fill="%s" font-size="13" font-family="monospace">%s</text>%s</svg>') % (W, H, W, H, BG, FG, esc(title), ''.join(o))
    # the spectrograms and the sound files
    os.makedirs('%s/snd' % out, exist_ok=True)
    os.makedirs('%s/img' % out, exist_ok=True)
    sig_t = [amp(x) for x in octs[1:]]
    sig_h = [amp(x) for x in wo[1:]]
    wav_file('%s/snd/%s_true.wav' % (out, name), sig_t[frm - 1:])
    wav_file('%s/snd/%s_her.wav' % (out, name), sig_h[frm - 1:])
    spectrogram(sig_t, '%s/img/%s_true_spec.png' % (out, name))
    spectrogram(sig_h, '%s/img/%s_her_spec.png' % (out, name))
    extra = ('<div class=sound><div><b>true</b> <audio controls src="snd/%s_true.wav"></audio><img src="img/%s_true_spec.png"></div>'
             '<div><b class=her>hers</b> <audio controls src="snd/%s_her.wav"></audio><img src="img/%s_her_spec.png"></div>'
             '<p class=note>Spectrograms: time across, frequency up, the prompt then the continuation; each clip loops so the ear can '
             'hold it.</p></div>') % (name, name, name, name)
    return svg + extra


# ---------------------------------------------------------------- her alphabet and vocabulary


def unit_label(b, kind):
    if kind in ('raster', 'wave'):
        return ''.join('%x' % lvl(x) if lvl(x) is not None else ('|' if x == 0x0A else '.') for x in b)
    return show(b, 18)


def vocabulary(rowsets, kind_list):
    """Units cut at her news peaks over every true row of the kinds: count, total code; and the alphabet: each octet's count and
    code."""
    units = collections.defaultdict(lambda: [0, 0])
    alpha = collections.defaultdict(lambda: [0, 0])
    nu = 0
    for rows in rowsets:
        for label, row in rows.items():
            if kind_of(label) not in kind_list:
                continue
            for (a, b, s, code) in units_of(row):
                u = units[s]
                u[0] += 1
                u[1] += code
                nu += 1
            for p in row:
                al = alpha[bytes([p[2]])]
                al[0] += 1
                al[1] += p[3]
    return units, alpha, nu


def scatter_svg(items, total, title, kind, W=560, H=420, label_n=34):
    """Code against count: x the count's own code (-log2 of the share), y her mean code; the diagonal is a counting table's code."""
    if not items:
        return ''
    pts = [(-math.log2(c / total), code / c / ONE, s, c) for s, (c, code) in items.items()]
    mx = max(max(p[0] for p in pts), max(p[1] for p in pts), 1) * 1.05
    L, B = 44, 34
    sx = (W - L - 12) / mx
    sy = (H - B - 34) / mx
    X = lambda v: L + v * sx  # noqa: E731
    Y = lambda v: H - B - v * sy  # noqa: E731
    o = ['<svg class=plate viewBox="0 0 %d %d" width="%d" height="%d" xmlns="http://www.w3.org/2000/svg">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % BG,
         '<text x="8" y="14" fill="%s" font-size="12" font-family="monospace">%s</text>' % (FG, esc(title))]
    below = sum(c for x, y, s, c in pts if y < x)
    allc = sum(c for *_r, c in pts)
    o.append('<text x="8" y="28" fill="%s" font-size="10.5" font-family="monospace">%d distinct, %d in all; %d%% of them sit below the '
             'line</text>' % (DIM, len(pts), allc, round(100 * below / max(1, allc))))
    for t in range(0, int(mx) + 1, max(1, int(mx // 8))):
        o.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="%s"/>' % (X(t), H - B, X(t), H - B + 4, DIM))
        o.append('<text x="%.1f" y="%d" fill="%s" font-size="9" font-family="monospace" text-anchor="middle">%d</text>' % (X(t), H - B + 14, DIM, t))
        o.append('<text x="%d" y="%.1f" fill="%s" font-size="9" font-family="monospace" text-anchor="end">%d</text>' % (L - 4, Y(t) + 3, DIM, t))
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-dasharray="4 3"/>' % (X(0), Y(0), X(mx), Y(mx), DIM))
    o.append('<text x="%.1f" y="%d" fill="%s" font-size="10" font-family="monospace" text-anchor="end">bits a count gives it (fewer: more '
             'common)</text>' % (W - 8, H - 4, DIM))
    o.append('<text x="10" y="%.1f" fill="%s" font-size="10" font-family="monospace" transform="rotate(-90 10 %.1f)" text-anchor="middle">'
             'her code for it, bits</text>' % (H / 2, DIM, H / 2))
    pts.sort(key=lambda p: -p[3])
    for x, y, s, c in pts:
        n = len(s)
        col = CLASS_RAMP[min(len(CLASS_RAMP) - 1, 2 + 2 * min(4, n - 1))]
        o.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="%s" fill-opacity="0.7"/>' % (X(x), Y(y), 1.2 + min(3.5, math.log2(c + 1) / 3), col))
    boxes = []
    for x, y, s, c in pts[:label_n * 3]:
        lab = unit_label(s, kind)
        bx, by_, bw = X(x) + 4, Y(y) - 3, 6.1 * len(lab)
        if any(bx < b[0] + b[2] and b[0] < bx + bw and abs(by_ - b[1]) < 10 for b in boxes):
            continue
        boxes.append((bx, by_, bw))
        o.append('<text x="%.1f" y="%.1f" fill="%s" font-size="10" font-family="monospace">%s</text>' % (bx, by_, FG, esc(lab)))
        if len(boxes) >= label_n:
            break
    o.append('</svg>')
    return ''.join(o)


def classes_svg(units, title, kind, W=1100, per=14):
    """Her units grouped by their mean code in whole bits: the classes her code lengths make, the commonest units of each."""
    by = collections.defaultdict(list)
    for s, (c, code) in units.items():
        by[min(24, 2 * int(code / c / ONE / 2))].append((c, s))
    ks = sorted(by)
    if not ks:
        return ''
    cw = (W - 16) / len(ks)
    H = 58 + per * 13 + 20
    o = ['<svg class=plate viewBox="0 0 %d %d" width="%d" height="%d" xmlns="http://www.w3.org/2000/svg">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % BG,
         '<text x="8" y="14" fill="%s" font-size="12" font-family="monospace">%s</text>' % (FG, esc(title))]
    for i, k in enumerate(ks):
        x = 8 + i * cw
        us = sorted(by[k], reverse=True)
        n = sum(c for c, _ in us)
        o.append('<rect x="%.1f" y="22" width="%.1f" height="4" fill="%s"/>' % (x, cw - 3, class_colour(k + 0.5)))
        o.append('<text x="%.1f" y="38" fill="%s" font-size="10" font-family="monospace">%s bits</text>' % (
            x, FG, '%d-%d' % (k, k + 2) if k < 24 else '24+'))
        o.append('<text x="%.1f" y="50" fill="%s" font-size="10" font-family="monospace">%d units</text>' % (x, DIM, n))
        for m, (c, s) in enumerate(us[:per]):
            o.append('<text x="%.1f" y="%d" fill="%s" font-size="10" font-family="monospace">%s</text>' % (
                x, 64 + m * 13, FG if m < 3 else DIM, esc(unit_label(s, kind)[:max(3, int(cw / 6.2))])))
    o.append('</svg>')
    return ''.join(o)


# ---------------------------------------------------------------- the page


def pick(rows, kind, n):
    return [k for k in rows if kind_of(k) == kind][:n]


def text_kind_plates(kind, ref, wri, mref, mwri, cons, nrows):
    out = []
    arith = kind in ARITH or kind in SEQ
    keys = pick(ref, kind, nrows)
    right = 0
    tot = 0
    for k in [x for x in ref if kind_of(x) == kind]:
        if not arith or k not in wri:
            continue
        r, w = octets(ref[k]), octets(wri[k])
        t, h = arith_answer(r, w, ref[k][0][1])
        tot += 1
        right += t.strip() == h.strip()
    for key in keys:
        r = ref[key]
        frm = r[0][1]
        lines = [('%s · %s · the true text: grey is the prompt she is given, white what follows' % (kind, key), FG), code_line(r, frm)]
        lines += motion_line(r, mref.get(key), cons) or []
        out.append(text_svg(r, mref.get(key), cons, kind, lines, frm))
        if key in wri:
            w = wri[key]
            ro, wo = octets(r), octets(w)
            if arith:
                t, h = arith_answer(ro, wo, frm)
                verdict = 'right' if t.strip() == h.strip() else 'wrong'
                said = esc(show(h, 60)) if h.strip() else '(nothing: she ends the line at once)'
                l1 = ('her write · her answer %s · the true %s · %s' % (said, esc(show(t, 60)), verdict), NEWS if verdict == 'wrong' else LOUD)
            else:
                cont_t, cont_h = ro[frm:], wo[frm:]
                same = sum(1 for a, b in zip(cont_t, cont_h) if a == b)
                l1 = ('her write · %d octets · %d the same as the true at the same place · the longest run of the true she writes: %d · '
                      'the longest run of her prompt she writes again: %d' % (len(cont_h), same, lcs_run(cont_h, cont_t),
                                                                              lcs_run(cont_h, ro[1:frm])), NEWS)
            lines = [l1, code_line(w, frm)]
            lines += motion_line(w, mwri.get(key), cons) or []
            out.append(text_svg(w, mwri.get(key), cons, kind, lines, frm))
    head = ''
    if arith and tot:
        head = '<p class=fig>her answers on the panel: <b class="%s">%d right of %d</b></p>' % ('loud' if right else 'news', right, tot)
    return head + ''.join(out)


def legend():
    fr = ' '.join('<span style="color:%s">%s</span>' % (c, esc(k)) for k, c in FRAMES.items())
    cl = ' '.join('<span style="background:%s;color:#000">&nbsp;%d&nbsp;</span>' % (c, 2 * i) for i, c in enumerate(CLASS_RAMP))
    return ('<div class=legend><p><span style="color:%s">news</span> is a cell\'s ground (the code past her face\'s expectation) · '
            '<span style="color:%s">tension</span> the bar above a cell (her stores pulling against each other there) · '
            '<span style="color:%s">power</span> news times flow, <span style="color:%s">violet</span> where it flows out · '
            '<span style="color:%s">loudness</span> the count the deepest store has heard</p>'
            '<p>text: the thin line on top of a cell is the frame of the store that sheds the most code there (the depth she '
            'reads the place at); the thin line under a cell is <span style="color:%s">power</span> (violet where it flows out)</p>'
            '<p>motion: an arc from the place that charged a store to the later place that reads it, coloured by the reading '
            'holder\'s frame: %s; dashed where the frame holds the locked delay ring; bright where the unit repeats, faint where it '
            'does not</p><p>her units (cut where her news peaks) are underlined by their code in bits: %s</p></div>') % (
        NEWS, TENSION, POWER, OUT, LOUD, POWER, fr, cl)


CSS = '''body{background:#0b0b0b;color:#e6e6e6;font:13px/1.45 monospace;margin:0;padding:12px 16px}
h1{font-size:18px;margin:4px 0 8px}h2{font-size:16px;margin:28px 0 6px;border-top:1px solid #444;padding-top:10px}
h3{font-size:14px;margin:18px 0 4px;color:#fff}a{color:#3fb6ff}nav a{margin-right:14px}
.plate{display:block;margin:4px 0 10px;max-width:none}.wide{overflow-x:auto}.legend p{margin:3px 0}
.fig{margin:4px 0}.news{color:#ff4f86}.loud{color:#4be08a}.her{color:#ff4f86}.note{color:#8a8a8a;margin:2px 0}
.sound{display:flex;gap:18px;flex-wrap:wrap;align-items:flex-start}.sound div{display:flex;flex-direction:column;gap:4px}
.sound img{width:520px;height:132px;image-rendering:auto}.row{display:flex;gap:12px;flex-wrap:wrap;align-items:flex-start}
table.laps{border-collapse:collapse}table.laps td{border:1px solid #333;padding:2px 6px;vertical-align:top;white-space:pre-wrap;word-break:break-all;max-width:360px}
hr{border:0;border-top:1px solid #333;margin:3px 0}'''


def plain(bs, n):
    t = ''.join('\u21b5\n' if b == 0x0A else chr(b) if 0x20 <= b < 0x7F else '\u00b7' for b in bs[:n])
    return esc(t) + ('\u2026' if len(bs) > n else '')


def cell(kind, ro, octs, frm, her):
    """One write in a table cell, in its kind's own form: an image, a wave, an answer, or the text as written."""
    if kind == 'raster':
        g, h = grid_of(octs)
        im = Image.new('RGB', (28, max(h, 1)), (11, 11, 11))
        for j, (x, y) in g.items():
            v = lvl(octs[j]) if x < 28 else None
            if v is not None:
                c = RAS[v]
                im.putpixel((x, y), (c, c, c) if j >= frm else (c // 3 + 14, c // 3 + 24, c // 3 + 44))
        return '<img src="%s" width=112>' % png_uri(im, 4)
    if kind == 'wave':
        ls = [lvl(o) for o in octs]
        pts = ' '.join('%.1f,%.1f' % (j * 260 / len(ls), 30 - (v - 6) * 4.4) for j, v in enumerate(ls) if v is not None and j)
        xm = frm * 260 / len(ls)
        return ('<svg width=260 height=60><rect width=260 height=60 fill="#0b0b0b"/><line x1="%.1f" y1="0" x2="%.1f" y2="60" stroke="#555"/>'
                '<polyline points="%s" fill="none" stroke="%s"/></svg>') % (xm, xm, pts, NEWS if her else FG)
    if kind in ARITH or kind in SEQ:
        t, h = arith_answer(ro, octs, frm)
        if not her:
            return '<span style="color:#a8a8a8">%s</span>%s' % (plain(bytes(ro[max(1, frm - 30):frm]), 30), plain(t, 80))
        ok = t.strip() == h.strip()
        return '<span class=%s>%s</span>' % ('loud' if ok else 'news', plain(h, 80) if h.strip() else '(she ends the line)')
    if not her:
        return '<span style="color:#a8a8a8">%s</span>%s' % (plain(bytes(octs[max(1, frm - 40):frm]), 40), plain(bytes(octs[frm:]), 200))
    return '<span class=her>%s</span>' % plain(bytes(octs[frm:]), 200)


def laps_section(run, laps, kinds):
    """Her write at each checkpoint, every kind, the first lines of each."""
    o = ['<table class=laps><tr><td>kind</td><td>true</td>%s</tr>' % ''.join('<td>lap %s</td>' % l for l in laps)]
    refs = {}
    wris = {}
    for l in laps:
        d = '%s/field_%s' % (run, l)
        wris[l] = load('%s/written.tsv' % d)
        refs[l] = load('%s/reference.tsv' % d)
    r0 = refs[laps[-1]]
    for kind in kinds:
        ks = pick(r0, kind, 1)
        if not ks:
            continue
        k = ks[0]
        frm = r0[k][0][1]
        ro = octets(r0[k])
        cells = [cell(kind, ro, ro, frm, False)]
        for l in laps:
            cells.append(cell(kind, ro, octets(wris[l][k]), frm, True) if k in wris[l] else '')
        o.append('<tr><td>%s</td>%s</tr>' % (esc(kind), ''.join('<td>%s</td>' % c for c in cells)))
    o.append('</table>')
    return ''.join(o)


def part_bars(arms, kinds_of_family, family):
    """Each part of a family's kinds: the news (bits past expectation, positive) on the true continuation, arm beside arm, summed over
    each arm's runs; a bar a run so the runs' own spread stands beside the difference."""
    names = list(arms)
    data = {}
    for nm in names:
        runs = []
        for d in arms[nm]:
            p = '%s/field_750/reference.tsv' % d
            if not os.path.exists(p):
                continue
            rows = load(p)
            by = collections.defaultdict(int)
            for label, row in rows.items():
                kd = kind_of(label)
                if kd not in kinds_of_family:
                    continue
                octs = octets(row)
                cls = classes(kd.split(':')[0] if kd in ('raster', 'wave') else kd, octs)
                frm = row[0][1]
                for p_ in row:
                    if p_[0] >= frm and p_[0] < len(cls) and cls[p_[0]]:
                        by[cls[p_[0]]] += max(news_of(p_), 0)
            runs.append(by)
        data[nm] = runs
    parts = collections.Counter()
    for runs in data.values():
        for by in runs:
            for k, v in by.items():
                parts[k] += v
    plist = [k for k, _ in parts.most_common(12)]
    if not plist:
        return ''
    mx = max((by.get(k, 0) for runs in data.values() for by in runs for k in plist), default=1) or 1
    W, rowh = 1100, 14 * max(1, sum(len(r) for r in data.values())) + 18
    H = 30 + len(plist) * rowh
    o = ['<svg class=plate viewBox="0 0 %d %d" width="%d" height="%d" xmlns="http://www.w3.org/2000/svg">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % BG,
         '<text x="8" y="16" fill="%s" font-size="12" font-family="monospace">%s: news past expectation on the true continuation, part by '
         'part, a bar a run (bits)</text>' % (FG, esc(family))]
    cols = ['#9a9a9a', '#ff4f86', '#3fb6ff', '#ffe14d']
    y = 30
    for k in plist:
        o.append('<text x="8" y="%d" fill="%s" font-size="11" font-family="monospace">%s</text>' % (y + 11, FG, esc(k)))
        yy = y + 14
        for i, nm in enumerate(names):
            for r, by in enumerate(data[nm]):
                v = by.get(k, 0)
                w = (W - 470) * v / mx
                o.append('<rect x="300" y="%d" width="%.1f" height="11" fill="%s"/>' % (yy, w, cols[i % 4]))
                o.append('<text x="%.1f" y="%d" fill="%s" font-size="10" font-family="monospace">%s run %d · %.0f</text>' % (
                    306 + w, yy + 9, cols[i % 4], esc(nm), r + 1, v / ONE))
                yy += 14
        y += rowh
    o.append('</svg>')
    return ''.join(o)


def arm_writes(arms, kinds):
    names = list(arms)
    o = ['<table class=laps><tr><td>kind</td><td>true</td>%s</tr>' % ''.join('<td>%s</td>' % esc(n) for n in names)]
    loaded = {nm: [load('%s/field_750/written.tsv' % d) for d in arms[nm] if os.path.exists('%s/field_750/written.tsv' % d)] for nm in names}
    base = None
    for nm in names:
        for d in arms[nm]:
            p = '%s/field_750/reference.tsv' % d
            if os.path.exists(p):
                base = load(p)
                break
        if base:
            break
    if not base:
        return ''
    for kind in kinds:
        arith = kind in ARITH or kind in SEQ
        ks = [k for k in base if kind_of(k) == kind]
        if not ks:
            continue
        k = ks[0]
        frm = base[k][0][1]
        ro = octets(base[k])
        cells = [cell(kind, ro, ro, frm, False)]
        for nm in names:
            parts = []
            for w in loaded[nm]:
                c = cell(kind, ro, octets(w[k]), frm, True) if k in w else ''
                if arith:
                    right = sum(1 for kk in ks if kk in w and (lambda t, h: t.strip() == h.strip())(
                        *arith_answer(octets(base[kk]), octets(w[kk]), base[kk][0][1])))
                    c += '<br><span class=%s>%d of %d right</span>' % ('loud' if right else 'news', right, len(ks))
                parts.append(c)
            cells.append('<hr>'.join(parts))
        o.append('<tr><td>%s</td>%s</tr>' % (esc(kind), ''.join('<td>%s</td>' % c for c in cells)))
    o.append('</table>')
    return ''.join(o)


def page(out, title, run, arms=None, longs=None):
    os.makedirs(out, exist_ok=True)
    laps = sorted((int(d.split('_')[1]) for d in os.listdir(run) if d.startswith('field_')))
    lap = laps[-1]
    d = '%s/field_%d' % (run, lap)
    ref, wri = load('%s/reference.tsv' % d), load('%s/written.tsv' % d)
    mref, mwri = load_motion('%s/reference_motion.tsv' % d), load_motion('%s/written_motion.tsv' % d)
    cons = contacts('%s/contacts.tsv' % d)
    held = load('%s/held.tsv' % d) if os.path.exists('%s/held.tsv' % d) else {}
    nav = ['<a href="#%s">%s</a>' % (fam.replace(' ', '-').replace(',', ''), esc(fam)) for fam, _ in FAMILIES]
    nav += ['<a href="#vocabulary">her alphabet and vocabulary</a>', '<a href="#laps">lap by lap</a>']
    if arms:
        nav.append('<a href="#arms">group credit</a>')
    body = ['<h1>%s</h1>' % esc(title),
            '<p class=fig>Lap %d. Every kind of the panel, her write beside the true one, each drawn in its own lattice with the field\'s '
            'measures and motion on it. %s</p>' % (lap, '' if mref else '<b class=news>This run wrote no motion: arcs are absent.</b>'),
            '<nav>%s</nav>' % ' '.join(nav), legend()]
    for fam, kinds in FAMILIES:
        body.append('<h2 id="%s">%s</h2>' % (fam.replace(' ', '-').replace(',', ''), esc(fam)))
        for kind in kinds:
            ks = pick(ref, kind, 4 if (kind in ARITH or kind in SEQ) else 1)
            if not ks:
                continue
            body.append('<h3>%s</h3>' % esc(kind))
            if kind == 'raster':
                for key in pick(ref, kind, 3):
                    if key in wri:
                        body.append('<div class=wide>%s</div>' % raster_svg(ref[key], wri[key], mref.get(key), cons, '%s · %s' % (kind, key)))
            elif kind == 'wave':
                for i, key in enumerate(pick(ref, kind, 3)):
                    if key in wri:
                        body.append('<div class=wide>%s</div>' % wave_svg(ref[key], wri[key], mref.get(key), cons, '%s · %s' % (kind, key), out,
                                                                           'wave%d' % i))
            else:
                body.append('<div class=wide>%s</div>' % text_kind_plates(kind, ref, wri, mref, mwri, cons, 4 if (kind in ARITH or kind in SEQ) else 1))
    body.append('<h2 id="vocabulary">her alphabet and vocabulary</h2><p class=fig>Units are the true rows cut where her news peaks, '
                'the rule her particles close by. Each point is a unit (or, for the alphabet, an octet): across, the bits a table that '
                'only counted it would spend on it; up, the bits she spends on it in its place. Below the dashed line her context '
                'buys code; above it she pays more than a count would.</p>')
    for fam, kinds in FAMILIES:
        units, alpha, nu = vocabulary([ref, held], kinds)
        if not units:
            continue
        kind0 = kinds[0]
        hers = collections.Counter()
        for label, row in wri.items():
            if kind_of(label) in kinds:
                frm_ = row[0][1]
                for (a_, b_, s_, code_) in units_of([p_ for p_ in row if p_[0] >= frm_]):
                    hers[s_] += 1
        nh = sum(hers.values())
        known = sum(c for u, c in hers.items() if u in units)
        top_h = ', '.join('%s (%d)' % (esc(unit_label(u, kind0)), c) for u, c in hers.most_common(14))
        body.append('<p class=fig>%s, her writes cut the same way: %d units, %d%% of them units of the true rows; her commonest: %s</p>' % (
            esc(fam), nh, round(100 * known / max(1, nh)), top_h))
        body.append('<h3>%s</h3><div class=row>%s%s</div>%s' % (
            esc(fam), scatter_svg(units, nu, '%s: her units, code against count' % fam, kind0),
            scatter_svg(alpha, sum(c for c, _ in alpha.values()), '%s: her alphabet, code against count' % fam, kind0, label_n=60),
            classes_svg(units, '%s: her units by code length, the commonest of each class' % fam, kind0)))
    body.append('<h2 id="laps">lap by lap</h2>')
    body.append('<div class=wide>%s</div>' % laps_section(run, laps, [k for _, ks in FAMILIES for k in ks]))
    if arms:
        body.append('<h2 id="arms">group credit beside the arms without it</h2>')
        if longs:
            body.append('<p class=fig>%s</p>' % longs)
        allk = [k for _, ks in FAMILIES for k in ks]
        body.append('<div class=wide>%s</div>' % arm_writes(arms, allk))
        for fam, kinds in FAMILIES:
            body.append('<div class=wide>%s</div>' % part_bars(arms, kinds, fam))
    body.append('<p class=note>Ruler: research/records/receipts/2026-12-06_motion/motion.py, reading the level\'s probe on the card '
                '(hnn live … field=1).</p>')
    with open('%s/index.html' % out, 'w') as f:
        f.write('<!DOCTYPE html><html><head><meta charset="utf-8"><title>%s</title><style>%s</style></head><body>%s</body></html>' % (
            esc(title), CSS, ''.join(body)))


if __name__ == '__main__':
    a = sys.argv[1:]
    arms = None
    longs = None
    if len(a) >= 4 and a[3]:
        arms = collections.OrderedDict()
        for part in a[3].split(';'):
            nm, ds = part.split('=')
            arms[nm] = ds.split(',')
    if len(a) >= 5:
        longs = a[4]
    page(a[0], a[1], a[2], arms, longs)
