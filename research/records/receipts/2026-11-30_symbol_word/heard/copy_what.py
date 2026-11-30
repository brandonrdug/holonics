# What stands in an item's place under a copy: rows "copy s1 .. sn = r1 .. r(k-1) " with every lowercase letter, capital, digit,
# opening bracket and the line's end asked at item k (the earlier items at the reference).   copy_what.py OUT_ROWS PARTS
import random, sys, string
rng = random.Random(2026113002)
asked_all = list(string.ascii_lowercase) + list(string.ascii_uppercase) + list(string.digits) + list('([{') + ['\\n']
out = []
for name, s, reps in (('lowercase', string.ascii_lowercase, 20), ('capitals', string.ascii_uppercase, 8)):
    for rep in range(reps):
        n = rng.randint(3, 6)
        src = [rng.choice(s) for _ in range(n)]
        for k in range(n):
            known = 'copy ' + ' '.join(src) + ' = ' + ''.join(x + ' ' for x in src[:k])
            for a in asked_all:
                out.append(f'{name}:{rep}:{k}:{"".join(src)}:{a}\t{known}\t{a}')
parts = int(sys.argv[2])
for i in range(parts):
    open(f'{sys.argv[1]}.{i}.tsv', 'w').write('\n'.join(out[i::parts]) + '\n')
print(len(out))
