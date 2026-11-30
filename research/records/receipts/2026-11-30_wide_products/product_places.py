import sys
X = sys.argv[1]
for n in sys.argv[2:]:
    agg = {}
    for b in (0, 1, 3):
        try: rows = [l.rstrip('\n').split('\t') for l in open(f'{X}/cross_{n}_b{b}/forms.written', newline='\n')]
        except FileNotFoundError: continue
        for label, e, w, r in rows:
            k = label.split(':')[1]
            if not k.startswith('product-w'): continue
            last = e.split('\\n')[-1]; m = int(last.split('*')[1].split('=')[0])
            if m in (0, 1): continue
            first = w.split('\\n')[0].strip()
            a = agg.setdefault(k, [0]*6)
            a[0] += 1; a[1] += first == r; a[2] += len(first) == len(r)
            a[3] += first[-1:] == r[-1:]; a[4] += first[:1] == r[:1]
            # per-place agreement, right-aligned
            a[5] += sum(x == y for x, y in zip(first[::-1], r[::-1])) / max(len(r), 1)
    print(n, ' '.join(f"{k}: n={a[0]} whole={a[1]} len={a[2]} units={a[3]} lead={a[4]} places={a[5]/a[0]:.2f}" for k, a in sorted(agg.items())))
