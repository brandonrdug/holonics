# Rows whose answer stands in the known text, so her own face's code at each answer item is read with the earlier items at the
# reference: copy and reverse on lowercase, capitals and digits.   forced_rows.py OUT
import random, sys, string
rng = random.Random(2026113001)
sets = {'lowercase': string.ascii_lowercase, 'capitals': string.ascii_uppercase, 'digits': string.digits}
out = []
for move in ('copy', 'reverse'):
    for name, s in sets.items():
        for rep in range(60):
            n = rng.randint(3, 6)
            src = [rng.choice(s) for _ in range(n)]
            ans = src if move == 'copy' else src[::-1]
            known = move + ' ' + ' '.join(src) + ' = ' + ' '.join(ans)
            out.append(f'{move}-{name}:{rep}:{n}\t{known}\t\\n')
open(sys.argv[1], 'w').write('\n'.join(out) + '\n'); print(len(out))
