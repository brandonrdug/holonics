import sys, re, glob
LN2 = 0.693147
def parse(p):
    t = open(p, errors='replace').read()
    out = {}
    m = re.search(r"## News at the face.*?\n(.*?)\n\n", t, re.S)
    for line in m.group(1).splitlines():
        f = line.split()
        out[f[0]] = [float(x) for x in f[1:]]
    m = re.search(r"## Unseen files.*?\n(.*?)\n\n", t, re.S)
    for line in m.group(1).splitlines():
        f = line.split()
        out['unseen_' + f[0]] = float(f[1])
    m = re.search(r"# wall ([\d.]+) s, (\d+) places a second over the whole diet, (\d+) at the end", t)
    out['speed'] = (m.group(2), m.group(3))
    m = re.search(r"## Founding: (.*)", t)
    out['founding'] = m.group(1) if m else ''
    return out
for p in sys.argv[1:]:
    try:
        o = parse(p)
    except Exception as e:
        print(p, 'not ready', e); continue
    print('==', p, '| speed', o['speed'], '|', o['founding'])
    for r in ('prose', 'lean', 'rust'):
        v = o[r]
        late = sum(v[5:]) / 5
        print('  %-5s nats/octet: first tenth %.3f | tenths 2-5 %s | tenths 6-10 %s | unseen, no deposit %.3f' % (
            r, v[0]*LN2, ' '.join('%.3f' % (x*LN2) for x in v[1:5]), ' '.join('%.3f' % (x*LN2) for x in v[5:]), o['unseen_'+r]*LN2))
