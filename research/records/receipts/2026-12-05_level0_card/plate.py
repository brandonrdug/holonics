#!/usr/bin/env python3
"""The field beyond surprise, as a page of plates (a ruler; the lead, December 6). Reads what `hnn live ... field=1` writes at a
checkpoint (DIR/held.tsv, reference.tsv, written.tsv, contacts.tsv) with the field's measures beyond the code, each per place, in
2^-16 of a bit unless said:

  news      the code past the face's own expected code: the comparison's effort (signed)
  tension   the holders' push that cancels in their sum: each holder's weighed term of the face's exponent is a push, centred in the
            face's own measure; the tension is the sum of their squares less the square of their sum, over the three rings, in bits
            squared: positive where pushes oppose (frustration), negative where they cohere (atlas `receiver.half-is-incoherence`,
            `receiver.two-receivers-meet-keep-heat`); a contact's share is its push less its pairing with the sum
  flow      the code the arrived unit sheds when every holder takes one deposit of it: what her modes carry of the news
  power     news times flow, a port's effort times its flow (`wave.emanation-infall-split`): positive where news falls in and her
            modes take it, negative where the unit was easier than her face expected and the deposit still moves her
  loudness  the count the deepest holder has heard (a count, not bits); temperature is loudness over code
            (`heat.loudness-per-nat-temperature`), a count a bit

and writes OUT/index.html with its pictures (img/*.png) and sounds (snd/*.wav): images with each measure as a map, sound with its
spectrogram and her write's, the field's own spectrum beside the sound's, text with the edges in tension drawn as arcs to their
sources, and every measure part by part in each kind's own geometry. Sums and shares a part; no figure is a mean over a line.
usage: plate.py OUT TITLE LINE_DIR[,LINE_DIR2] [ARM_NAME ARM_DIR1,ARM_DIR2 LINE_NAME LINE_DIR1,LINE_DIR2]"""
import sys, os, collections, html, wave
import numpy as np
from PIL import Image

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from field import classes, kind_of, lvl, RAS, WAV, ORDER  # noqa: E402

ONE = 65536
MEASURES = [('news', 'news', '#ff5c8a'), ('tension', 'tension', '#ffa23a'), ('flow', 'flow', '#8fd3ff'),
            ('power', 'power', '#ffe066'), ('loud', 'loudness', '#7ee2a8')]
COL = {k: c for k, _, c in MEASURES}
NEG = {'news': '#6f7f99', 'tension': '#d9e4ef', 'power': '#b49cff'}
TEXT_KINDS = ['books', 'theory', 'logic', 'code', 'science', 'web', 'wikidata', 'acts']


# a place: j, from, octet, code, ent, deep, tension, flow, loud, t1, h1, t2, h2 (all sums over the rings in 2^-16 bits)
def load(path):
    rows = collections.OrderedDict()
    seen = collections.Counter()
    key, last = None, None
    with open(path) as f:
        head = next(f).rstrip('\n').split('\t')
        wide = 'heat5' in head  # an older binary's field has the code alone: its measures beyond it read as zero
        for l in f:
            a = l.rstrip('\n').split('\t')
            j = int(a[1])
            if a[0] != last or key is None or j <= rows[key][-1][0]:
                seen[a[0]] += 1
                key = a[0] if seen[a[0]] == 1 else '%s#%d' % (a[0], seen[a[0]])
                last = a[0]
            v = [int(x) for x in a[4:10]] + ([int(x) for x in a[13:]] if wide else [0] * 9 + [-1, 0, -1, 0])
            code, ent = v[0] + v[1] + v[2], v[3] + v[4] + v[5]
            ten, flo = v[6] + v[7] + v[8], v[9] + v[10] + v[11]
            rows.setdefault(key, []).append((j, int(a[2]), int(a[3]), code, ent, int(a[11]), ten, flo, v[12], v[15], v[16], v[17], v[18]))
    return rows


def contacts(path):
    out = {}
    with open(path) as f:
        next(f)
        for l in f:
            a = l.rstrip('\n').split('\t')
            out[int(a[0])] = (int(a[2], 16), a[6], a[4] == '1')
    return out


def edges(cons):
    """Each contact's reference (the standing contact of most sources whose sources it holds) and the sources it adds: its edge."""
    out = {}
    for i, (m, _name, _st) in cons.items():
        best, bp = None, -1
        for k, (m2, _, st2) in cons.items():
            if k != i and st2 and (m2 & m) == m2 and m2 != m and bin(m2).count('1') > bp:
                best, bp = k, bin(m2).count('1')
        add = m & ~(cons[best][0] if best is not None else 0)
        out[i] = (best, add, source_names(add))
    return out


def source_names(m):
    by = collections.OrderedDict()
    for b in range(24):
        if m >> b & 1:
            by.setdefault(b // 3 + 1, []).append('579'[b % 3])
    s = ['%dback[%s]' % (lag, '.'.join(r) if len(r) < 3 else 'whole') for lag, r in by.items()]
    if m >> 24 & 1:
        s.insert(0, 'locked ring')
    return ' '.join(s) or 'its own frequency'


def lags(m):
    return sorted({b // 3 + 1 for b in range(24) if m >> b & 1})


def octets(places):
    n = max(p[0] for p in places) + 1
    o = [0] * n
    for p in places:
        o[p[0]] = p[2]
    return o


def measures(p):
    news = p[3] - p[4]
    return {'code': p[3], 'news': news, 'tension': p[6], 'flow': p[7], 'power': news * p[7] // ONE, 'loud': p[8]}


# ---------------------------------------------------------------- part tables


def part_sums(rows, only_from=False):
    by = collections.OrderedDict()
    for label, places in rows.items():
        kind = kind_of(label)
        cls = classes(kind, octets(places))
        k = by.setdefault(kind, collections.defaultdict(lambda: collections.defaultdict(int)))
        for p in places:
            if only_from and p[0] < p[1]:
                continue
            part = cls[p[0]] if p[0] < len(cls) else None
            if part is None:
                continue
            m = measures(p)
            s = k[part]
            s['places'] += 1
            for x in ('code', 'tension', 'flow'):
                s[x] += m[x]
            s['news+'] += max(m['news'], 0)
            s['tension'] -= m['tension']
            s['tension'] += max(m['tension'], 0)
            s['coh'] += min(m['tension'], 0)
            s['in'] += max(m['power'], 0)
            s['out'] += min(m['power'], 0)
            s['loud'] += m['loud']
            s.setdefault('louds', [])
            s['louds'].append(m['loud'])
    return by


def finding(parts, what):
    """The part that holds the most of a measure, with its share of the places: a title read off the table."""
    tot = collections.defaultdict(int)
    for s in parts.values():
        for x in ('places', 'news+', 'tension', 'flow', 'in'):
            tot[x] += s[x]
    if not tot['places']:
        return what
    out = []
    for x, name in (('news+', 'news'), ('tension', 'tension'), ('flow', 'flow'), ('in', 'power in')):
        p = max(parts, key=lambda k: parts[k][x])
        out.append((p, name, round(100 * parts[p][x] / (tot[x] or 1)), round(100 * parts[p]['places'] / tot['places'])))
    by = collections.OrderedDict()
    for p, name, sh, pl in out:
        by.setdefault((p, pl), []).append('%d%% of the %s' % (sh, name))
    s = '; '.join('%s (%d%% of the %s) holds %s' % (p, pl, what, ', '.join(v)) for (p, pl), v in by.items())
    return s[0].upper() + s[1:]


def b(x):
    return '{:,}'.format(round(x / ONE))


def pct(a, t):
    return '%d%%' % round(100 * a / t) if t else '-'


def part_table(parts):
    names = [p for p in ORDER if p in parts] + [p for p in parts if p not in ORDER]
    tot = collections.defaultdict(int)
    for p in names:
        for x, v in parts[p].items():
            if x != 'louds':
                tot[x] += v
    h = ['<div class=scroll><table><thead><tr><th>part</th><th>places</th><th class=news>news<br><small>bits past expected</small></th>'
         '<th class=tension>tension<br><small>bits² cancelled</small></th><th class=coh>coherence<br><small>bits² reinforced</small></th>'
         '<th class=flow>flow<br><small>bits shed</small></th>'
         '<th class=power>power in<br><small>bits²</small></th><th class=power>power out<br><small>bits²</small></th>'
         '<th class=loud>loudness<br><small>median count</small></th><th>temperature<br><small>count a bit</small></th></tr></thead><tbody>']
    for p in names:
        s = parts[p]
        ls = sorted(s['louds'])
        med = ls[len(ls) // 2] if ls else 0
        temp = s['loud'] * ONE // s['code'] if s['code'] else 0
        h.append('<tr><td>%s</td><td>%s<small> %s</small></td>' % (html.escape(p), '{:,}'.format(s['places']), pct(s['places'], tot['places'])))
        for x in ('news+', 'tension', 'coh', 'flow', 'in'):
            h.append('<td>%s<small> %s</small></td>' % (b(abs(s[x])), pct(s[x], tot[x])))
        h.append('<td>%s<small> %s</small></td>' % (b(-s['out']), pct(s['out'], tot['out'])))
        h.append('<td>{:,}</td><td>{:,}</td></tr>'.format(med, temp))
    h.append('</tbody></table></div>')
    return ''.join(h)


# ---------------------------------------------------------------- colour


def hexrgb(c):
    return tuple(int(c[i:i + 2], 16) for i in (1, 3, 5))


GROUND = hexrgb('#0a2540')


def ramp(t, c, ground=GROUND):
    t = max(0.0, min(1.0, t))
    c = hexrgb(c) if isinstance(c, str) else c
    return tuple(int(g + (x - g) * t) for g, x in zip(ground, c))


def scale_of(vals, q=0.97):
    v = sorted(abs(x) for x in vals if x)
    return v[int(q * (len(v) - 1))] if v else 1


def span(vals, floor):
    """A map's range: from the 5th place in a hundred (zero where the measure has no floor) to the 97th."""
    v = sorted(vals)
    if not v:
        return 0.0, 1.0
    lo = v[len(v) // 20] if floor else 0.0
    hi = v[int(0.97 * (len(v) - 1))]
    return lo, (hi if hi > lo else lo + 1)


def save(img, path, k):
    img = img.resize((img.width * k, img.height * k), Image.Resampling.NEAREST)
    img.save(path)


# ---------------------------------------------------------------- images


def grid_of(octs):
    g, x, y = {}, 0, 0
    for j, o in enumerate(octs):
        if o == 0x0A:
            x, y = 0, y + 1
            continue
        g[(x, y)] = j
        x += 1
    return g, y + 1


def raster_plate(out, name, ref, wri):
    octs = octets(ref)
    frm = ref[0][1]
    g, h = grid_of(octs)
    w = 28
    at = {p[0]: measures(p) for p in ref}
    pics = []
    img = Image.new('RGB', (w, h), GROUND)
    for (x, y), j in g.items():
        v = lvl(octs[j]) if x < w else None
        if v is not None:
            c = RAS[v]
            img.putpixel((x, y), (c, c, c) if j >= frm else (c // 3 + 20, c // 3 + 40, c // 3 + 70))
    save(img, '%s/img/%s_ref.png' % (out, name), 6)
    pics.append(('the true continuation', 'img/%s_ref.png' % name))
    wo = octets(wri)
    gw, hw = grid_of(wo)
    img = Image.new('RGB', (w, max(hw, h)), GROUND)
    for (x, y), j in gw.items():
        v = lvl(wo[j]) if x < w else None
        if v is not None:
            c = RAS[v]
            img.putpixel((x, y), (c, c, c) if j >= frm else (c // 3 + 20, c // 3 + 40, c // 3 + 70))
    save(img, '%s/img/%s_her.png' % (out, name), 6)
    pics.append(('her write', 'img/%s_her.png' % name))
    for key, label, colr in MEASURES:
        vals = [at[j][key] for j in at if j >= frm]
        signed = key in ('news', 'tension', 'power')
        tf = (lambda v: float(np.log1p(max(v, 0)))) if key == 'loud' else (lambda v: float(abs(v))) if signed else float
        lo, top = span([tf(v) for v in vals], key == 'loud')
        img = Image.new('RGB', (w, h), GROUND)
        for (x, y), j in g.items():
            if x < w and j in at:
                v = at[j][key]
                c = NEG[key] if signed and v < 0 else colr
                img.putpixel((x, y), ramp((tf(v) - lo) / (top - lo or 1), c))
        save(img, '%s/img/%s_%s.png' % (out, name, key), 6)
        pics.append((label, 'img/%s_%s.png' % (name, key)))
    return pics


# ---------------------------------------------------------------- sound


def amp(o):
    v = lvl(o)
    return WAV[v] if v is not None else 0


def wav_file(path, samples, loops=24):
    a = np.array(samples, dtype=float)
    a = a / (np.abs(a).max() or 1) * 20000
    n = len(a)
    fade = np.ones(n)
    k = min(32, n // 4)
    fade[:k] = np.linspace(0, 1, k)
    fade[-k:] = np.linspace(1, 0, k)
    one = (a * fade).astype('<i2')
    with wave.open(path, 'wb') as f:
        f.setnchannels(1)
        f.setsampwidth(2)
        f.setframerate(16000)
        f.writeframes(np.tile(one, loops).tobytes())


MAGMA = [(0, 0, 4), (40, 11, 84), (101, 21, 110), (159, 42, 99), (212, 72, 66), (245, 125, 21), (250, 193, 39), (252, 253, 191)]


def magma(t):
    t = max(0.0, min(1.0, t)) * (len(MAGMA) - 1)
    i = min(int(t), len(MAGMA) - 2)
    f = t - i
    return tuple(int(a + (b2 - a) * f) for a, b2 in zip(MAGMA[i], MAGMA[i + 1]))


def spectrogram(sig, path, win=64, hop=4, H=132):
    s = np.array(sig, dtype=float)
    s = s - s.mean()
    hann = np.hanning(win)
    frames = [s[i:i + win] * hann for i in range(0, len(s) - win, hop)]
    if not frames:
        return
    S = np.abs(np.fft.rfft(np.array(frames), axis=1)).T
    db = 20 * np.log10(S + 1e-3)
    lo, hi = np.percentile(db, 30), db.max()
    img = Image.new('RGB', (S.shape[1], S.shape[0]))
    for x in range(S.shape[1]):
        for y in range(S.shape[0]):
            img.putpixel((x, S.shape[0] - 1 - y), magma((db[y, x] - lo) / (hi - lo + 1e-9)))
    img = img.resize((S.shape[1] * 8, H), Image.Resampling.BILINEAR)
    img.save(path)


def strip(vals, colr, path, W, H=26, neg='#b49cff', floor=False):
    """A measure along a clip, a bar a sample: up from the floor where positive, in the second colour where negative."""
    lo, top = span([abs(v) for v in vals], floor)
    img = Image.new('RGB', (len(vals), H), GROUND)
    for x, v in enumerate(vals):
        t = max(0.0, min(1.0, (abs(v) - lo) / (top - lo or 1)))
        hh = int(t * (H - 2))
        c = colr if v >= 0 else neg
        for y in range(H - 1 - hh, H):
            img.putpixel((x, y), hexrgb(c))
    img.resize((W, H), Image.Resampling.NEAREST).save(path)


def wave_svg(o_ref, o_her, frm, W=900, H=120):
    def line(octs, colr):
        n = len(octs)
        pts = ' '.join('%.1f,%.1f' % (j * W / n, H / 2 - amp(o) / 3300 * (H / 2 - 4)) for j, o in enumerate(octs) if j > 0)
        return '<polyline points="%s" fill="none" stroke="%s" stroke-width="1.4"/>' % (pts, colr)
    n = len(o_ref)
    xm = frm * W / n
    return ('<svg viewBox="0 0 %d %d" preserveAspectRatio="none" class=wave><rect x="%.1f" y="0" width="%.1f" height="%d" fill="#ffffff10"/>'
            '%s%s<line x1="%.1f" y1="0" x2="%.1f" y2="%d" stroke="#ffffff80" stroke-dasharray="3 3"/></svg>') % (
        W, H, xm, W - xm, H, line(o_ref, '#ffffffc0'), line(o_her, '#ff5c8a'), xm, xm, H)


def field_spectrum(rows):
    """Over every wave row's places past its prompt: the power spectrum of the sound, of her news and of her tension, each at its
    own scale, on one axis of frequency (the field's own periods beside the sound's)."""
    acc = {k: np.zeros(65) for k in ('sound', 'news', 'tension', 'flow')}
    n = 0
    for label, places in rows.items():
        if kind_of(label) != 'wave':
            continue
        ps = [p for p in places if p[0] >= p[1]]
        if len(ps) < 128:
            continue
        ser = {'sound': [amp(p[2]) for p in ps], 'news': [measures(p)['news'] for p in ps], 'tension': [p[6] for p in ps],
               'flow': [p[7] for p in ps]}
        for k, v in ser.items():
            a = np.array(v[:128], dtype=float)
            a = (a - a.mean()) * np.hanning(128)
            acc[k] += np.abs(np.fft.rfft(a)) ** 2
        n += 1
    return acc, n


def spectrum_svg(acc, W=900, H=240):
    out = ['<svg viewBox="0 0 %d %d" class=spec>' % (W, H)]
    L, R, T, B = 52, 120, 14, 34
    for f in (0, 2000, 4000, 6000, 8000):
        x = L + (W - L - R) * f / 8000
        out.append('<line x1="%.0f" y1="%d" x2="%.0f" y2="%d" stroke="#ffffff22"/><text x="%.0f" y="%d" class=ax>%s</text>' % (
            x, T, x, H - B, x, H - B + 18, '%d kHz' % (f // 1000) if f else '0'))
    for d in (0, -10, -20, -30, -40):
        y = T + (H - T - B) * (-d / 40)
        out.append('<line x1="%d" y1="%.0f" x2="%d" y2="%.0f" stroke="#ffffff14"/><text x="%d" y="%.0f" class=ax text-anchor="end">%d dB</text>' % (
            L, y, W - R, y, L - 6, y + 4, d))
    labs = []
    for k, colr in (('sound', '#ffffff'), ('news', COL['news']), ('tension', COL['tension']), ('flow', COL['flow'])):
        s = acc[k][1:]
        db = 10 * np.log10(s / s.max() + 1e-6)
        db = np.maximum(db, -40)
        pts = ' '.join('%.1f,%.1f' % (L + (W - L - R) * (i + 1) / 64, T + (H - T - B) * (-d / 40)) for i, d in enumerate(db))
        out.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="2"/>' % (pts, colr))
        labs.append([T + (H - T - B) * (-db[-4:].mean() / 40) + 4, colr, k])
    labs.sort()
    for i in range(1, len(labs)):
        labs[i][0] = max(labs[i][0], labs[i - 1][0] + 17)
    for y, colr, k in labs:
        out.append('<text x="%d" y="%.1f" class=lab fill="%s">%s</text>' % (W - R + 10, y, colr, k))
    out.append('</svg>')
    return ''.join(out)


# ---------------------------------------------------------------- text


def text_svg(places, eds, upto=380, cols=88):
    """Her text as a line of type: each letter's ground is its news, the bar beneath its flow, and above it an arc from the letter
    to each source its most tense edge adds, as thick as that edge's heat."""
    ps = places[:upto]
    if not ps:
        return ''
    top_news = scale_of([measures(p)['news'] for p in ps])
    top_h = scale_of([p[10] for p in ps], 0.99)
    cut = sorted(p[10] for p in ps)[int(0.8 * (len(ps) - 1))]
    top_f = scale_of([p[7] for p in ps])
    cw, lh, arc = 10.2, 58, 24
    lines, cur = [], []
    for p in ps:
        cur.append(p)
        if p[2] == 0x0A or len(cur) >= cols:
            lines.append(cur)
            cur = []
    if cur:
        lines.append(cur)
    W = cols * cw + 16
    H = len(lines) * lh + 8
    out = ['<svg viewBox="0 0 %.0f %d" class=txt style="max-width:%.0fpx">' % (W, H, W)]
    for li, ln in enumerate(lines):
        y0 = li * lh + arc + 8
        xs = {p[0]: 8 + i * cw for i, p in enumerate(ln)}
        for p in ln:
            x = xs[p[0]]
            m = measures(p)
            if m['news'] > 0:
                out.append('<rect x="%.1f" y="%d" width="%.1f" height="17" fill="%s" opacity="%.2f"/>' % (
                    x, y0, cw, COL['news'], min(1, m['news'] / top_news) * 0.85))
            fh = min(1, p[7] / top_f) * 6 if top_f else 0
            if fh > 0.4:
                out.append('<rect x="%.1f" y="%d" width="%.1f" height="%.1f" fill="%s"/>' % (x + 1, y0 + 19, cw - 2, fh, COL['flow']))
            ch = '⏎' if p[2] == 0x0A else chr(p[2]) if 0x20 <= p[2] < 0x7F else '·'
            out.append('<text x="%.1f" y="%d" class=ch>%s</text>' % (x + cw / 2, y0 + 13, html.escape(ch)))
            if p[9] >= 0 and p[10] >= cut and p[9] in eds:
                for lag in lags(eds[p[9]][1]):
                    src = p[0] - lag
                    if src in xs:
                        x1, x2 = xs[src] + cw / 2, x + cw / 2
                        w = 0.6 + 2.6 * min(1, p[10] / top_h)
                        out.append('<path d="M%.1f %d Q%.1f %.1f %.1f %d" fill="none" stroke="%s" stroke-width="%.1f" opacity="0.8"/>' % (
                            x1, y0 - 1, (x1 + x2) / 2, y0 - 6 - min(arc, 3 * lag + 4), x2, y0 - 1, COL['tension'], w))
    out.append('</svg>')
    return ''.join(out)


# ---------------------------------------------------------------- junctions


def junctions(rows):
    by = collections.OrderedDict()
    for label, places in rows.items():
        kind = kind_of(label)
        k = by.setdefault(kind, collections.Counter())
        for p in places:
            if p[9] >= 0:
                k[p[9]] += p[10]
            if p[11] >= 0:
                k[p[11]] += p[12]
    return by


def junction_table(by, eds, cons, kinds):
    allc = collections.Counter()
    for k in kinds:
        allc.update(by.get(k, {}))
    top = [c for c, _ in allc.most_common(10)]
    h = ['<div class=scroll><table class=jt><thead><tr><th>the edge: sources it adds</th><th>to</th>']
    h += ['<th>%s</th>' % html.escape(k) for k in kinds] + ['</tr></thead><tbody>']
    tot = {k: sum(by.get(k, {}).values()) for k in kinds}
    for c in top:
        ref = eds[c][0]
        h.append('<tr><td>%s</td><td><small>%s</small></td>' % (html.escape(eds[c][2]), html.escape(cons[ref][1] if ref is not None else '-')))
        for k in kinds:
            v = by.get(k, {}).get(c, 0)
            t = tot[k] or 1
            h.append('<td style="background:rgba(255,162,58,%.2f)">%s</td>' % (min(0.85, 1.6 * v / t), pct(v, t)))
        h.append('</tr>')
    h.append('</tbody></table></div>')
    return ''.join(h)


# ---------------------------------------------------------------- arms


def arm_table(a_dirs, b_dirs, a_name, b_name):
    """Each part's code and flow: arm less line, each pair of runs alone (no mean over pairs)."""
    def sums(d):
        r = part_sums(load(d + '/held.tsv'))
        r2 = part_sums(load(d + '/reference.tsv'), True)
        for k in r2:
            if k not in r:
                r[k] = r2[k]
        return r
    A = [sums(d) for d in a_dirs]
    B = [sums(d) for d in b_dirs]
    h = ['<div class=scroll><table class=kp><thead><tr><th>kind</th><th>part</th>']
    for x in ('code', 'flow'):
        for i in range(len(A)):
            h.append('<th class=%s>%s, pair %d<br><small>bits, %s less %s</small></th>' % (
                'news' if x == 'code' else x, x, i + 1, html.escape(a_name), html.escape(b_name)))
    h.append('</tr></thead><tbody>')
    order = [k for k in ['raster', 'wave'] + TEXT_KINDS if k in A[0]] + [k for k in A[0] if k not in ['raster', 'wave'] + TEXT_KINDS]
    for kind in order:
        allp = sum(v['places'] for v in A[0][kind].values())
        parts = [p for p in ORDER if p in A[0][kind] and A[0][kind][p]['places'] * 50 >= allp]
        for p in parts:
            h.append('<tr><td>%s</td><td>%s</td>' % (html.escape(kind), html.escape(p)))
            for x in ('code', 'flow'):
                for i in range(len(A)):
                    d = A[i][kind][p][x] - B[i].get(kind, {}).get(p, {}).get(x, 0)
                    cls = 'neg' if d < 0 else 'pos' if d > 0 else ''
                    h.append('<td class=%s>%s</td>' % (cls, b(d)))
            h.append('</tr>')
    h.append('</tbody></table></div>')
    return ''.join(h)


def lap_table(dirs, names):
    S = []
    for d in dirs:
        r = part_sums(load(d + '/held.tsv'))
        r2 = part_sums(load(d + '/reference.tsv'), True)
        for k in r2:
            if k not in r:
                r[k] = r2[k]
        S.append(r)
    h = ['<div class=scroll><table class=kp><thead><tr><th>kind</th><th>part</th>']
    for x in ('news+', 'tension', 'flow'):
        cls = 'news' if x == 'news+' else x
        h += ['<th class=%s>%s<br><small>lap %s</small></th>' % (cls, x.rstrip('+'), n.split('_')[1]) for n in names]
    h.append('</tr></thead><tbody>')
    for kind in ['raster', 'wave'] + TEXT_KINDS:
        if kind not in S[-1]:
            continue
        for p in [q for q in ORDER if q in S[-1][kind]]:
            if S[-1][kind][p]['places'] * 50 < sum(v['places'] for v in S[-1][kind].values()):
                continue
            h.append('<tr><td>%s</td><td>%s</td>' % (html.escape(kind), html.escape(p)))
            for x in ('news+', 'tension', 'flow'):
                h += ['<td>%s</td>' % b(r.get(kind, {}).get(p, {}).get(x, 0)) for r in S]
            h.append('</tr>')
    h.append('</tbody></table></div>')
    return ''.join(h)


# ---------------------------------------------------------------- page

STYLE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'plate.css')).read()


def page(out, title, dirs, arm=None):
    os.makedirs(out + '/img', exist_ok=True)
    os.makedirs(out + '/snd', exist_ok=True)
    d = dirs[0]
    cons = contacts(d + '/contacts.tsv')
    eds = edges(cons)
    ref = load(d + '/reference.tsv')
    wri = load(d + '/written.tsv')
    held = load(d + '/held.tsv')
    P = part_sums(held)
    R = part_sums(ref, True)
    o = ['<!DOCTYPE html><html lang=en><head><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">'
         '<title>%s</title><link rel=preconnect href="https://fonts.googleapis.com"><link rel=stylesheet '
         'href="https://fonts.googleapis.com/css2?family=Hanken+Grotesk:wght@300;400;600;700&family=JetBrains+Mono:wght@400&display=swap">'
         '<style>%s</style></head><body>' % ('Her field by part', STYLE)]
    o.append(HEAD.format(title=html.escape(title)))
    o.append(LEGEND)
    # vision
    o.append('<section class=band id=vision><h2>Images. %s</h2><p class=lede>' % html.escape(finding(R.get('raster', {}), 'pixels')) + 'Each plate is one panel image: the prompt dim, the continuation bright, then each measure as a '
             'map over the true continuation. Power out (violet) is where a pixel was easier than her face expected.</p>')
    shown = [k for k in ref if kind_of(k) == 'raster'][:6]
    for k in shown:
        wk = k if k in wri else None
        if wk is None:
            continue
        pics = raster_plate(out, k.replace(':', '_').replace('#', '_'), ref[k], wri[wk])
        o.append('<figure class=plate><figcaption>%s</figcaption><div class=pics>' % html.escape(k))
        for lab, src in pics:
            key = [m for m, l, c in MEASURES if l == lab]
            cls = ' class=%s' % key[0] if key else ''
            o.append('<div><img src="%s" alt="%s"><span%s>%s</span></div>' % (src, html.escape(lab), cls, html.escape(lab)))
        o.append('</div></figure>')
    o.append('<h3>Image parts, over the panel images past their prompts</h3>' + part_table(R.get('raster', {})))
    o.append('</section>')
    # sound
    o.append('<section class=band id=sound><h2>Sound. %s</h2><p class=lede>Sixteen ' % html.escape(finding(R.get('wave', {}), 'samples')) + ''
             'kilohertz, thirteen levels a sample. Each panel clip is 351 samples (22 ms): the prompt, then the true continuation '
             '(white) or hers (pink). The players loop a clip 24 times so the ear can hold it. Under the spectrograms, her field along '
             'the true clip, sample by sample.</p>')
    acc, nw = field_spectrum(ref)
    o.append('<figure class=card><figcaption>The field\'s own spectrum beside the sound\'s, over the %d wave clips past their prompts '
             '(128 samples each, each curve at its own scale)</figcaption>%s</figure>' % (nw, spectrum_svg(acc)))
    wk = [k for k in ref if kind_of(k) == 'wave'][:4]
    for k in wk:
        if k not in wri:
            continue
        r, w = ref[k], wri[k]
        frm = r[0][1]
        nm = k.replace(':', '_').replace('#', '_')
        o_r, o_w = octets(r), octets(w)
        spectrogram([amp(x) for x in o_r[1:]], '%s/img/%s_spec_ref.png' % (out, nm))
        spectrogram([amp(x) for x in o_w[1:]], '%s/img/%s_spec_her.png' % (out, nm))
        wav_file('%s/snd/%s_ref.wav' % (out, nm), [amp(x) for x in o_r[frm:]])
        wav_file('%s/snd/%s_her.wav' % (out, nm), [amp(x) for x in o_w[frm:]])
        at = {p[0]: measures(p) for p in r}
        n = len(o_r)
        for key, label, colr in MEASURES[:4]:
            strip([at.get(j, {}).get(key, 0) for j in range(1, n)], colr, '%s/img/%s_%s.png' % (out, nm, key), 900, neg=NEG.get(key, colr))
        o.append('<figure class="plate sound"><figcaption>%s</figcaption>%s<div class=specs><div><img src="img/%s_spec_ref.png" alt="spectrogram, true"><span>'
                 'true, spectrogram (0 to 8 kHz)</span><audio controls preload=none src="snd/%s_ref.wav"></audio></div><div><img '
                 'src="img/%s_spec_her.png" alt="spectrogram, hers"><span class=news>hers, spectrogram</span><audio controls preload=none '
                 'src="snd/%s_her.wav"></audio></div></div><div class=strips>' % (html.escape(k), wave_svg(o_r, o_w, frm), nm, nm, nm, nm))
        for key, label, colr in MEASURES[:4]:
            o.append('<div><span class=%s>%s</span><img src="img/%s_%s.png" alt="%s"></div>' % (key, label, nm, key, label))
        o.append('</div></figure>')
    o.append('<h3>Sound parts, over the panel clips past their prompts</h3>' + part_table(R.get('wave', {})))
    o.append('</section>')
    # text
    o.append('<section class=band id=text><h2>Text, the books. %s</h2><p class=lede>Pink ground: news. Blue ' % html.escape(finding(P.get('books', {}), 'letters')) + ''
             'bar: flow. Amber arcs: from a letter back to each source that its most opposed contact adds to the contact it extends, thick '
             'where that contact\'s share of the tension is large (drawn at the clip\'s most tense fifth of its places). Each clip is a '
             'held document of the store.</p>')
    for kind in TEXT_KINDS:
        ks = [k for k in held if kind_of(k) == kind]
        if not ks:
            ks = [k for k in ref if kind_of(k) == kind]
            src = ref
        else:
            src = held
        if not ks:
            continue
        o.append('<figure class="plate text"><figcaption>%s</figcaption><div class=scroll>%s</div></figure>' % (
            html.escape(', '.join(ks[:2])), ''.join(text_svg(src[k], eds) for k in ks[:2])))
    o.append('<h3>Text parts, held documents</h3><div class=tabs>')
    for kind in TEXT_KINDS:
        if kind in P:
            o.append('<details%s><summary>%s</summary>%s</details>' % (' open' if kind == 'books' else '', html.escape(kind), part_table(P[kind])))
    o.append('</div></section>')
    # junctions
    J = junctions(held)
    J.update({k: v for k, v in junctions(ref).items() if k not in J})
    o.append('<section class=band id=edges><h2>Which edges carry the tension, kind by kind</h2><p class=lede>Each row is an edge: a '
             'contact and the sources it adds to the contact it extends. A cell is that edge\'s share of the kind\'s tension (the share of '
             'the two contacts whose push the others cancel most, at every place).</p>')
    o.append(junction_table(J, eds, cons, ['raster', 'wave'] + TEXT_KINDS))
    o.append('</section>')
    # laps
    laps = [x for x in ('field_250', 'field_500', 'field_750') if os.path.isdir(os.path.join(os.path.dirname(d.rstrip('/')), x))]
    if len(laps) > 1:
        o.append('<section class=band id=laps><h2>From lap 250 to 750 the tension on the outline, the turns and words&#x27; first letters rises in every kind, the letters inside words lose theirs everywhere but the acts, and the news stays</h2><p class=lede>The same panel and held '
                 'documents read at each checkpoint of the first run: each part\'s bits of news, tension and flow.</p>')
        o.append(lap_table([os.path.join(os.path.dirname(d.rstrip('/')), x) for x in laps], laps))
        o.append('</section>')
    if len(dirs) > 1:
        o.append('<section class=band id=runs><h2>The second run, part by part</h2>')
        R2 = part_sums(load(dirs[1] + '/reference.tsv'), True)
        P2 = part_sums(load(dirs[1] + '/held.tsv'))
        o.append('<p class=lede>The same panel and held documents, read on a second run of the line from nothing (its own founded '
                 'contacts, so its edges differ; its parts\' shares are the test).</p>')
        o.append('<h3>Images</h3>' + part_table(R2.get('raster', {})) + '<h3>Sound</h3>' + part_table(R2.get('wave', {})) +
                 '<h3>Text, the books</h3>' + part_table(P2.get('books', {})))
        o.append('</section>')
    if arm:
        a_name, a_dirs, b_name, b_dirs = arm
        o.append('<section class=band id=arm><h2>%s against %s, part by part</h2><p class=lede>Bits summed over each part; text over the '
                 'held documents, images and sound over the panel past its prompts. Blue: the arm holds less.</p>' % (
                     html.escape(a_name), html.escape(b_name)))
        o.append(arm_table(a_dirs, b_dirs, a_name, b_name) + '</section>')
    o.append(FOOT)
    o.append('</body></html>')
    with open(out + '/index.html', 'w') as f:
        f.write(''.join(o))


HEAD = '''<header class="band top"><h1>{title}</h1><p class=lede>Level zero on the card, the line at lap 750, read place by place.
Surprise is one face of the field. Beside it: the tension on the edges between her stores, the flow her stores take, the power
that crosses her ports, and how loud the store that holds a place has grown. Every figure is a sum or share over a part in its kind's
own geometry.</p><nav class=scroll><a href="#vision">Images</a><a href="#sound">Sound</a><a href="#text">Text</a><a href="#edges">Edges</a>
<a href="#laps">Laps</a><a href="#runs">Second run</a><a href="#arm">The lock's turn</a></nav></header>'''

LEGEND = '''<section class="band legend"><div class=terms>
<div><b class=news>news</b><p>The code at the arrived unit past the face's own expected code: the comparison's effort. Signed.</p></div>
<div><b class=tension>tension</b><p>Each holder pushes the face; the tension is the push that cancels when the pushes are summed (their squares
less the square of their sum). Positive where her stores pull against each other at the place, negative (pale) where they cohere.
In bits squared.</p></div>
<div><b class=flow>flow</b><p>The code the arrived unit sheds when every holder takes one deposit of it: what her modes carry of the news.</p></div>
<div><b class=power>power</b><p>News times flow, effort times flow at her port. In where news falls in and is taken; out (violet) where the unit
was easier than expected and the deposit still moves her. News no mode carries has no power.</p></div>
<div><b class=loud>loudness</b><p>The count the deepest holder has heard. Temperature is loudness over code: the count a bit costs.</p></div>
</div></section>'''

FOOT = '''<footer class=band><p>Measured on the card by the level's probe (<code>hnn live … field=1</code>), ruler
<code>research/records/receipts/2026-12-05_level0_card/plate.py</code>. Bits are 2<sup>−16</sup> fixed point summed and shown whole.</p></footer>'''


if __name__ == '__main__':
    a = sys.argv[1:]
    arm = None
    if len(a) >= 7:
        arm = (a[3], a[4].split(','), a[5], a[6].split(','))
    page(a[0], a[1], a[2].split(','), arm)
