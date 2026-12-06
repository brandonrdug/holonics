"""Her walk on her rings, for the viewer `rings.html` (a ruler).

Every octet is a word on her rings of 5, 7 and 9. The viewer lays the 315 words on one torus: around the big circle the digits of
rings 5 and 9 read together as their one residue mod 45, around the tube the digit of ring 7, so octets one apart sit next to each
other along one closed strand. A row is a walk on it. This writes, for the first row of each kind of the panel (each oscillator's
period apart), the true walk and hers; at every place each holder of a store (the root left out) with the place of the row where it
last held the same site, if it did (a return: the contact's context recurred, a loop closed in its frame); and the closed parts of
the continuation with her bits over each (the formal record's section 4l).

Usage: rings.py FIELD_DIR OUT
Writes OUT/rows.json (the frames, the contacts and the list) and OUT/rows/N.json (one a row).
"""
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from motion import FRAMES, frame, kind_of, layout, load, load_motion, lvl, octets  # noqa: E402
# this directory's parts.py by its path: motion puts the December 5 receipts, which hold another parts.py, ahead on the path
_spec = importlib.util.spec_from_file_location('motion_parts', os.path.join(HERE, 'parts.py'))
_parts = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_parts)
cuts = _parts.cuts

ONE = 65536
TEXT_COLS = 64
RASTER = 28


def lattice(kind, octs):
    """Each place's (x, y) in its kind's own lattice; an image's row ends have none."""
    if kind == 'raster':
        pos, k = {}, 0
        for j in range(1, len(octs)):
            if octs[j] != 0x0A:
                pos[j] = (k % RASTER, k // RASTER)
                k += 1
        return 'raster', pos
    if kind == 'wave' or kind.startswith('osc'):
        return 'wave', {j: (j - 1, lvl(octs[j]) if lvl(octs[j]) is not None else -1) for j in range(1, len(octs))}
    return 'text', dict(layout(octs, TEXT_COLS)[0])


def glyph(o, lat):
    if lat != 'text' and lvl(o) is not None:
        return 'ℓ%d' % lvl(o)
    return '·' if o == 32 else '↵' if o == 10 else chr(o) if 32 < o < 127 else '%02x' % o


def read_contacts(path):
    out = {}
    with open(path) as f:
        next(f)
        for l in f:
            a = l.rstrip('\n').split('\t')
            m = int(a[2], 16)
            out[int(a[0])] = {'mask': m, 'sources': int(a[3]), 'standing': a[4] == '1', 'name': a[6]}
    return out


def holds(mo, places, li):
    """At each place, [layer, a] for every holder: a is the last place of the row where the same contact held the same site, or -1."""
    last, out = {}, []
    for j in places:
        here = []
        for c, s, _fl in mo.get(j, []):
            if c in li:
                here.append([li[c], last.get((c, s), -1)])
        for c, s, _fl in mo.get(j, []):
            if c in li:
                last[(c, s)] = j
        out.append(here)
    return out


def main():
    d, out = sys.argv[1], sys.argv[2]
    cons = read_contacts(d + '/contacts.tsv')
    ref, wri = load(d + '/reference.tsv'), load(d + '/written.tsv')
    mref, mwri = load_motion(d + '/reference_motion.tsv'), load_motion(d + '/written_motion.tsv')
    fams = list(FRAMES)
    order = sorted((c for c in cons if cons[c]['mask'] != 0),
                   key=lambda c: (fams.index(frame(cons[c]['mask'])), cons[c]['sources'], c))
    li = {c: i for i, c in enumerate(order)}
    layers = [[c, '%x' % cons[c]['mask'], fams.index(frame(cons[c]['mask'])), cons[c]['sources'], cons[c]['name']] for c in order]
    os.makedirs(out + '/rows', exist_ok=True)
    listing, done = [], set()
    for label, row in ref.items():
        kind = kind_of(label)
        key = (kind, label.split(':')[-1] if kind.startswith('osc') else '')
        if key in done or label not in wri or label not in mref or label not in mwri:
            continue
        done.add(key)
        tru, her = octets(row), octets(wri[label])
        n = min(len(tru), len(her))
        frm = row[0][1]
        lat, pos = lattice(kind, tru)
        places = [j for j in range(1, n) if j in pos]
        tcode = {p[0]: p[3] for p in row}
        hcode = {p[0]: p[3] for p in wri[label]}
        parts = []
        for a, b in cuts(kind, label, tru, frm):
            if b > n:
                continue
            parts.append([a, b, round(sum(tcode.get(j, 0) for j in range(a, b)) / ONE, 2), int(her[a:b] == tru[a:b])])
        r = {'label': label, 'kind': kind, 'lattice': lat, 'from': frm, 'places': places,
             'xy': [list(pos[j]) for j in places],
             'true': [tru[j] for j in places], 'hers': [her[j] for j in places],
             'tcode': [round(tcode.get(j, 0) / ONE, 3) for j in places], 'hcode': [round(hcode.get(j, 0) / ONE, 3) for j in places],
             'thold': holds(mref[label], places, li), 'hhold': holds(mwri[label], places, li), 'parts': parts,
             'glyphs': {str(o): glyph(o, lat) for o in set(tru[j] for j in places) | set(her[j] for j in places)},
             'tlev': [lvl(tru[j]) if lvl(tru[j]) is not None else -1 for j in places],
             'hlev': [lvl(her[j]) if lvl(her[j]) is not None else -1 for j in places],
             'hfull': her[1:n]}
        i = len(listing)
        with open('%s/rows/%d.json' % (out, i), 'w') as f:
            json.dump(r, f, separators=(',', ':'))
        listing.append({'n': i, 'label': label, 'kind': kind, 'places': len(places), 'from': frm,
                        'whole': sum(p[3] for p in parts), 'parts': len(parts)})
    with open(out + '/rows.json', 'w') as f:
        json.dump({'frames': [[k, v] for k, v in FRAMES.items()], 'layers': layers, 'rows': listing}, f, separators=(',', ':'))
    print(len(listing), 'rows', len(layers), 'contacts')


if __name__ == '__main__':
    main()
