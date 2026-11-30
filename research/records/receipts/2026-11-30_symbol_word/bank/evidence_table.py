# Reads the evidence rows' codes at the first answer place (15): for a source h and an asked symbol a, the bits a costs when h is the
# source, and the evidence h gives a: the mean cost of a over the other sources less its cost at h.
#   evidence_table.py ROWS OUT/codes.tsv
import sys, collections
rows = [l.split('\t')[0].split(':')[1].split('|') for l in open(sys.argv[1]).read().splitlines()]
cost = {}
for line in open(sys.argv[2]):
    w = line.rstrip('\n').split('\t')
    try: r, place = int(w[0]), int(w[2])
    except ValueError: continue
    if place != 15: continue
    name, h, a, role, owner, shared = rows[r]
    cost[(name, h, a)] = int(w[3]) / 2 ** 20
roles = collections.defaultdict(list)
for name, h, a, role, owner, shared in rows:
    if role == 'x': continue
    others = [cost[(name, g, a)] for (nm, g, b) in cost if nm == name and b == a and g != h]
    roles[(name, role)].append((cost[(name, h, a)], sum(others) / len(others)))
print('asked symbol by its role to the source; items; bits at its own source; bits at the other sources (mean); evidence from the source (bits)')
for (name, role), v in sorted(roles.items()):
    own = sum(x for x, _ in v) / len(v); oth = sum(y for _, y in v) / len(v)
    print(f'{name:6s} {role:9s} items={len(v):3d}  own={own:6.2f}  others={oth:6.2f}  evidence={oth - own:+6.2f}')
