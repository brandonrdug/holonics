"""inner_by_multiplier.py DIR TAG...: the products-by-multiplier panel's writes (`cross_TAG_b0/forms.written`) read against the reference
place by place, right-aligned: by multiplier and width, the lines whole, the units place, the leading place and the inner places written
at the reference, and the inner places written as the place's own product without its carry (`(a_p b) mod 10`) and as that plus the
tens of the product below (`(a_p b + ⌊a_(p−1) b / 10⌋) mod 10`, the carry one place deep)."""
import sys
d = sys.argv[1]
for tag in sys.argv[2:]:
    agg = {}
    for line in open(f'{d}/cross_{tag}_b0/forms.written', newline='\n'):
        label, e, w, r = line.rstrip('\n').split('\t')
        k = label.split(':')[1]
        a_s, b_s = e.split('=')[0].split('*'); a_s = a_s.strip(); b = int(b_s)
        first = w.split('\\n')[0].strip()
        s = agg.setdefault(k, [0] * 8)
        s[0] += 1; s[1] += first == r
        if len(first) != len(r):
            continue
        s[2] += first[-1] == r[-1]; s[3] += first[0] == r[0]
        dig = [int(c) for c in a_s[::-1]]
        for p in range(1, len(r) - 1):
            if p >= len(dig) or not first[::-1][p].isdigit():
                continue
            her = int(first[::-1][p])
            s[4] += 1; s[5] += her == int(r[::-1][p])
            s[6] += her == (dig[p] * b) % 10
            s[7] += her == (dig[p] * b + dig[p - 1] * b // 10) % 10
    print(tag)
    for k in sorted(agg, key=lambda k: (k.split('b')[0], int(k.split('b')[1]))):
        n, whole, u, lead, inner, ok, own, one = agg[k]
        print(f"  {k}: lines={n} whole={whole} units={u} lead={lead} inner={inner} written={ok} own_product={own} one_carry_deep={one}")
