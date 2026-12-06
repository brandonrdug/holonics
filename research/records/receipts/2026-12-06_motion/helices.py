"""Her walk as helices on her three rings, for the viewer `helices.html` (a ruler).

An octet is a word on her rings of 5, 7 and 9: its digits `u mod 5`, `u mod 7`, `u mod 9`. The viewer stands each ring as a
cylinder with the place as its height and the ring's digit as its angle, so a row is three strands, one a ring, and a step of the
digit by `+s` or `-s` (the shorter way round) is a turn of the strand to one hand or the other. The true continuation and hers are
strands on the same cylinders: one strand where their digits agree on that ring, two where they part, so each ring shows where she
leaves the row by itself. A contact's return (its sources at this place keyed the same site as at an earlier place of the row: its
context recurred, a loop closed in its frame) is a chord from the place to that earlier place on the rings its sources read.

One row of each domain of the panel (her languages, code, Lean, her acts, an image, a sound, a sum, a worked product, a copy and
three oscillators), each with every writer given (`NAME=FIELD_DIR`, the first the true walk's), and everything as counts: the code
of a digit as `1 in k` (`k = 2^bits` rounded, at least one), the closed parts and their whole bits, the steps by hand, and the
frequencies of frequencies of the contacts' sites (how many sites the row visits once, twice, ...).

Usage: helices.py OUT NAME=FIELD_DIR [NAME=FIELD_DIR ...]
Writes OUT/helices.json.
"""
import collections
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from motion import kind_of, load_motion  # noqa: E402


def by_path(name):
    spec = importlib.util.spec_from_file_location('helices_' + name, os.path.join(HERE, name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


cuts = by_path('parts').cuts
read_contacts = by_path('rings').read_contacts

ONE = 65536
RINGS = (5, 7, 9)
# one row of each domain, the first the panel holds
DOMAINS = [('language: books', 'persist:books:'), ('language: web', 'persist:web:'), ('language: science', 'persist:science:'),
           ('language: theory', 'persist:theory:'), ('Lean', 'persist:logic:'), ('code', 'persist:code:'),
           ('wikidata', 'persist:wikidata:'), ('her acts', 'persist:acts:'), ('an image', 'persist:raster:'),
           ('a sound', 'persist:wave:'), ('a sum', 'terrain:sum:'), ('a worked product', 'world:worked-product:'),
           ('a copy', 'terrain:copy:'), ('sine, period 12', 'osc:sine:12'), ('square, period 8', 'osc:square:8'),
           ('saw, period 8', 'osc:saw:8')]


def reads(mask):
    """The (delay, ring) pairs a contact's sources read: bits 0 to 23 are delay `b/3 + 1` on ring `b%3`; bit 24 the locked ring."""
    out = [[b // 3 + 1, RINGS[b % 3]] for b in range(24) if mask >> b & 1]
    return out


def load(path):
    """Each row of a field file (repeated labels keyed `label#n`, as `motion.load` keys them) as [(place, from, octet, code5, code7,
    code9)], the codes in 2^-16 of a bit."""
    rows, seen, key, last = collections.OrderedDict(), collections.Counter(), None, None
    with open(path) as f:
        next(f)
        for line in f:
            a = line.rstrip('\n').split('\t')
            j = int(a[1])
            if a[0] != last or key is None or j <= rows[key][-1][0]:
                seen[a[0]] += 1
                key = a[0] if seen[a[0]] == 1 else '%s#%d' % (a[0], seen[a[0]])
                last = a[0]
            rows.setdefault(key, []).append((j, int(a[2]), int(a[3]), int(a[4]), int(a[5]), int(a[6])))
    return rows


def octets(row):
    o = [0] * (max(p[0] for p in row) + 1)
    for p in row:
        o[p[0]] = p[2]
    return o


def one_in(code):
    """A digit's code as `1 in k`: the face held it at about one share in `k`."""
    return max(1, round(2 ** (code / ONE)))


def walk(row, places):
    """At each place: the octet, and on each ring the code of its digit as `1 in k`."""
    by = {p[0]: p for p in row}
    return ([by[j][2] if j in by else -1 for j in places],
            [[one_in(by[j][3 + k]) if j in by else 0 for k in range(3)] for j in places])


def returns(mo, places):
    """At each place, the returns of its holders: [contact, earlier place]; and the visits of every (contact, site)."""
    last, out, visits = {}, [], collections.Counter()
    for j in places:
        here = []
        for c, s, _ in mo.get(j, []):
            visits[(c, s)] += 1
            if (c, s) in last:
                here.append([c, last[(c, s)]])
        for c, s, _ in mo.get(j, []):
            last[(c, s)] = j
        out.append(here)
    return out, visits


def freq_of_freq(visits):
    """How many sites the row visited r times, r = 1 to 8 and more."""
    n = collections.Counter(min(v, 8) for v in visits.values())
    return [n[r] for r in range(1, 9)]


def main():
    out = sys.argv[1]
    writers = [a.split('=', 1) for a in sys.argv[2:]]
    first = writers[0][1]
    cons = read_contacts(first + '/contacts.tsv')
    contacts = {c: {'name': v['name'], 'sources': v['sources'], 'reads': reads(v['mask']), 'locked': bool(v['mask'] >> 24 & 1)}
                for c, v in cons.items()}
    ref, mref = load(first + '/reference.tsv'), load_motion(first + '/reference_motion.tsv')
    hers = [(name, load(d + '/written.tsv'), load_motion(d + '/written_motion.tsv')) for name, d in writers]
    rows = []
    for title, prefix in DOMAINS:
        label = next((lab for lab in ref if lab.startswith(prefix) and (not prefix.startswith('osc') or lab.split('#')[0] == prefix)),
                     None)
        if label is None:
            continue
        r = ref[label]
        frm = r[0][1]
        tru = octets(r)
        n = len(tru)
        places = list(range(1, n))
        t_oct, t_code = walk(r, places)
        t_ret, t_vis = returns(mref[label], places)
        parts = [[a, b] for a, b in cuts(kind_of(label), label, tru, frm) if b <= n]
        tcode = {p[0]: p[3] + p[4] + p[5] for p in r}
        row = {'title': title, 'label': label, 'from': frm, 'places': places, 'true': t_oct, 'tcode': t_code, 'treturns': t_ret,
               'tfreq': freq_of_freq(t_vis),
               'parts': [[a, b, round(sum(tcode.get(j, 0) for j in range(a, b)) / ONE)] for a, b in parts], 'hers': []}
        for name, wri, mwri in hers:
            if label not in wri:
                continue
            h_oct, h_code = walk(wri[label], places)
            h_ret, h_vis = returns(mwri.get(label, {}), places)
            her = octets(wri[label])
            row['hers'].append({'writer': name, 'octets': h_oct, 'code': h_code, 'returns': h_ret, 'freq': freq_of_freq(h_vis),
                                'whole': [int(len(her) >= b and her[a:b] == tru[a:b]) for a, b in parts]})
        rows.append(row)
    os.makedirs(out, exist_ok=True)
    with open(out + '/helices.json', 'w') as f:
        json.dump({'rings': RINGS, 'contacts': contacts, 'rows': rows}, f, separators=(',', ':'))
    print(len(rows), 'rows', len(contacts), 'contacts', os.path.getsize(out + '/helices.json'), 'octets')


if __name__ == '__main__':
    main()
