"""holon.py: pure-integer reference arithmetic for src/holon/holon.c and programs/holon.c.

Zero floats, zero true division, zero random draws. Derives the five deterministic lines held by reference/HOLON.txt.
"""

CHAR_BIT = 8
WORD_PLACES = 32
TORSION_MIN_SCALE = 16


def wp_cancel(a):
    f, b = a
    c = f if f < b else b
    return (f - c, b - c)


def wp_sub(a, b, heat):
    f, bk = a[0] + b[1], a[1] + b[0]
    c = f if f < bk else bk
    return (f - c, bk - c), heat + c + c


def wp_mag(a):
    return a[0] - a[1] if a[0] >= a[1] else a[1] - a[0]


def torsion_step(q1, q2, n, d):
    a = wp_cancel(q1)
    b = wp_cancel(q2)
    n2, d2 = n * n, d * d
    den = d2 + n2
    c_pair = (d2 - n2, 0) if d2 >= n2 else (0, n2 - d2)
    two_dn = (d * n) << 1
    ca_f = c_pair[0] * a[0] + c_pair[1] * a[1]
    ca_b = c_pair[0] * a[1] + c_pair[1] * a[0]
    sb_f, sb_b = two_dn * b[0], two_dn * b[1]
    q1_f, q1_b = ca_f + sb_b, ca_b + sb_f
    q1_c = q1_f if q1_f < q1_b else q1_b
    q1_f -= q1_c
    q1_b -= q1_c

    sa_f, sa_b = two_dn * a[0], two_dn * a[1]
    cb_f = c_pair[0] * b[0] + c_pair[1] * b[1]
    cb_b = c_pair[0] * b[1] + c_pair[1] * b[0]
    q2_f, q2_b = sa_f + cb_f, sa_b + cb_b
    q2_c = q2_f if q2_f < q2_b else q2_b
    q2_f -= q2_c
    q2_b -= q2_c
    return (q1_f // den, q1_b // den), (q2_f // den, q2_b // den)


def check_torsion_and_kirchhoff():
    q1, q2 = (10000, 0), (0, 0)
    e0 = wp_mag(q1) * wp_mag(q1)
    grew = 0
    for _ in range(12):
        q1, q2 = torsion_step(q1, q2, 3, 4)
        e = wp_mag(q1) * wp_mag(q1) + wp_mag(q2) * wp_mag(q2)
        if e > e0:
            grew = 1
    ports = [((1000, 0), 2), ((0, 400), 2), ((200, 0), 1), ((0, 0), 3)]
    heat = 0
    z_sum = sum(z for _, z in ports)
    sf = sum(z * a[0] for a, z in ports)
    sb = sum(z * a[1] for a, z in ports)
    uf, ub = (sf + sf) // z_sum, (sb + sb) // z_sum
    uc = uf if uf < ub else ub
    heat += uc + uc
    u = (uf - uc, ub - uc)
    b0, heat = wp_sub(u, ports[0][0], heat)
    for a, _ in ports[1:]:
        _, heat = wp_sub(u, a, heat)
    print(f"holon_torsion grew={grew} q1={q1[0]}:{q1[1]} q2={q2[0]}:{q2[1]} kirchhoff_b0={b0[0]}:{b0[1]} heat={heat}")


def check_holarchy():
    n_h = 4
    deg = [3, 3, 3, 3]
    off = [0, 3, 6, 9]
    z = [i + 1 for i in range(n_h) for _ in range(3)]
    af = [0] * 12
    ab = [0] * 12
    bf = [0] * 12
    bb = [0] * 12
    wires = [(off[i] + 1, off[(i + 1) % 4] + 0) for i in range(4)]
    wired = [False] * 12
    for pa, pb in wires:
        wired[pa] = True
        wired[pb] = True
    exposed = sum(1 for w in wired if not w)
    af[off[0] + 2] = 4096
    imb = 0
    for _ in range(3):
        for h in range(n_h):
            zs = sum(z[off[h] + i] for i in range(deg[h]))
            sf = sum(z[off[h] + i] * af[off[h] + i] for i in range(deg[h]))
            sb = sum(z[off[h] + i] * ab[off[h] + i] for i in range(deg[h]))
            uf, ub = (sf + sf) // zs, (sb + sb) // zs
            uc = uf if uf < ub else ub
            uf -= uc
            ub -= uc
            for i in range(deg[h]):
                idx = off[h] + i
                rf, rb = uf + ab[idx], ub + af[idx]
                c = rf if rf < rb else rb
                bf[idx], bb[idx] = rf - c, rb - c
        for pa, pb in wires:
            baf, bab, bbf, bbb = bf[pa], bb[pa], bf[pb], bb[pb]
            af[pb], ab[pb] = baf, bab
            af[pa], ab[pa] = bbf, bbb
            lhs = af[pa] * af[pa] + ab[pa] * ab[pa] + af[pb] * af[pb] + ab[pb] * ab[pb]
            rhs = baf * baf + bab * bab + bbf * bbf + bbb * bbb
            imb += lhs - rhs if lhs >= rhs else rhs - lhs
        af[off[0] + 2] = 0
    p2 = off[2] + 2
    print(f"holarchy_card holons={n_h} wires={len(wires)} exposed={exposed} imbalance={imb} h2_out={bf[p2]}:{bb[p2]}")


def check_receptors():
    env = slow_env = prev_env = lm = 0
    for i in range(64):
        mag = 800 if ((i // 16) & 1) else 40
        prev_env = env
        env = env - (env >> 4) + mag
        slow_env = slow_env - (slow_env >> 7) + mag
        if (prev_env >> 4) <= (slow_env >> 7) and (env >> 4) > (slow_env >> 7):
            lm += 1

    def cone_dist(c1, c2):
        s1, s2 = sum(c1), sum(c2)
        acc = sum(abs(c1[i] * s2 - c2[i] * s1) for i in range(len(c1)))
        return (acc * 4096) // (s1 * s2)

    print(f"receptors rod_landmarks={lm} metamer_same={cone_dist([10, 20, 50], [30, 60, 150])} metamer_diff={cone_dist([10, 20, 50], [50, 20, 10])}")


def discover_logic(stream):
    syms, sym_cnt, sym_idx = [], [], {}
    bg = {}
    prev = -1
    for s in stream:
        if s not in sym_idx:
            sym_idx[s] = len(syms)
            syms.append(s)
            sym_cnt.append(0)
        idx = sym_idx[s]
        sym_cnt[idx] += 1
        if prev != -1:
            bg[(prev, idx)] = bg.get((prev, idx), 0) + 1
        prev = idx
    n = len(stream)
    necks = set()
    for si, s in enumerate(syms):
        cnt = sym_cnt[si]
        if cnt < 2:
            continue
        self_c = bg.get((si, si), 0)
        bidir = uni = 0
        for x in range(len(syms)):
            hi = bg.get((x, si), 0) > 0
            ho = bg.get((si, x), 0) > 0
            if hi or ho:
                uni += 1
            if hi and ho:
                bidir += 1
        asym = uni > 0 and (uni - bidir) * 4 >= uni * 3
        sfreq = cnt * len(syms) * 2 >= n
        if self_c == 0 and (sfreq or asym):
            necks.add(s)

    def eval_t(o, c):
        w = neg = mw = zh = 0
        for s in stream:
            if s == o:
                w += 1
                if w > mw:
                    mw = w
            elif s == c:
                if w:
                    w -= 1
                    if w == 0:
                        zh += 1
                else:
                    neg += 1
        return mw, zh, neg

    torsion = []
    for oi, o in enumerate(syms):
        co = sym_cnt[oi]
        if co < WORD_PLACES:
            continue
        for ci, c in enumerate(syms):
            if oi == ci:
                continue
            cc = sym_cnt[ci]
            if cc < WORD_PLACES:
                continue
            hi, lo = (co, cc) if co > cc else (cc, co)
            if (hi - lo) * TORSION_MIN_SCALE > hi:
                continue
            mw, zh, neg = eval_t(o, c)
            if neg * 256 >= co or not mw or mw * TORSION_MIN_SCALE >= co or zh <= mw * 2:
                continue
            rmw, rzh, rneg = eval_t(c, o)
            if neg > rneg or (zh <= rzh and not (neg < rneg and mw > rmw)):
                continue
            torsion.append((o, c, mw))
    return syms, sym_cnt, necks, torsion, bg, sym_idx


def learn_and_eval_logic(stream, rec_sep, necks):
    # Parse records identically to holon.c
    def parse_rec(seg):
        spans = []
        cur = []
        for s in seg:
            if s in necks:
                if cur:
                    spans.append((cur, s))
                    cur = []
                elif spans:
                    pass
            else:
                cur.append(s)
        if cur:
            spans.append((cur, -1))
        return spans

    recs, cur = [], []
    for s in stream:
        if s == rec_sep:
            if cur:
                recs.append(parse_rec(cur))
                cur = []
        else:
            cur.append(s)
    if cur:
        recs.append(parse_rec(cur))

    fwd, rev = {}, {}
    base, carry, emit, nvotes, hvotes = {}, {}, {}, {}, {}

    def inc(tbl, k, v):
        d = tbl.setdefault(k, {})
        d[v] = d.get(v, 0) + 1

    def mode(tbl, k):
        d = tbl.get(k)
        return max(d.items(), key=lambda kv: kv[1])[0] if d else None

    for rec in recs:
        if len(rec) == 2 and len(rec[0][0]) == len(rec[1][0]):
            A, fold = rec[0]
            C, _ = rec[1]
            f = fwd.setdefault(fold, [0, 0])
            r = rev.setdefault(fold, [0, 0])
            for j in range(len(A)):
                f[1] += 1
                r[1] += 1
                if A[j] == C[j]:
                    f[0] += 1
                if A[len(A) - 1 - j] == C[j]:
                    r[0] += 1
        elif len(rec) == 3:
            A, op = rec[0]
            B, _ = rec[1]
            C, _ = rec[2]
            if A and B and C:
                a0, b0, c0 = A[-1], B[-1], C[-1]
                inc(base, (op, a0, b0), c0)
                if a0 == c0:
                    inc(nvotes, op, b0)
                if b0 == c0:
                    inc(nvotes, op, a0)

    for rec in recs:
        if len(rec) != 3:
            continue
        A, op = rec[0]
        B, _ = rec[1]
        C, _ = rec[2]
        z = mode(nvotes, op)
        if z is None or not A or not B or not C:
            continue
        L = max(len(A), len(B), len(C))
        prev = None
        for r in range(L):
            ar = A[len(A) - 1 - r] if r < len(A) else z
            br = B[len(B) - 1 - r] if r < len(B) else z
            cr = C[len(C) - 1 - r] if r < len(C) else z
            bc = mode(base, (op, ar, br))
            cin = 0
            if r > 0:
                if bc is None or cr != bc:
                    cin = 1
                    inc(carry, (op, ar, br), cr)
                    if ar == z and br == z:
                        inc(hvotes, op, cr)
                if prev is not None:
                    e = emit.setdefault(prev, [0, 0])
                    e[cin] += 1
            prev = (op, ar, br, cin)

    def infer_unary(A, fold):
        f = fwd.get(fold, [0, 1])
        r = rev.get(fold, [0, 1])
        return list(reversed(A)) if r[0] * (f[1] or 1) > f[0] * (r[1] or 1) else list(A)

    def infer_binary(A, op, B):
        z = mode(nvotes, op)
        if z is None:
            return []
        L = max(len(A), len(B))
        out_r, cin = [], 0
        for r in range(L):
            ar = A[len(A) - 1 - r] if r < len(A) else z
            br = B[len(B) - 1 - r] if r < len(B) else z
            cr = mode(carry if cin else base, (op, ar, br))
            if cr is None:
                cr = z
            out_r.append(cr)
            em = emit.get((op, ar, br, cin), [1, 0])
            cin = 1 if em[1] > em[0] else 0
        if cin:
            hd = mode(hvotes, op)
            if hd is not None and hd != z:
                out_r.append(hd)
        while len(out_r) > 1 and out_r[-1] == z:
            out_r.pop()
        return list(reversed(out_r))

    return infer_unary, infer_binary


def check_unsupervised_logic():
    alpha = "abcdefghij"
    s_cr = []
    for i in range(40):
        L = 2 + (i % 3)
        w = [ord(alpha[((i * 17 + j * j + j * 3) // (1 + (j & 1))) % 10]) for j in range(L)]
        s_cr.extend(w + [ord("=")] + w + [ord("\n")])
        s_cr.extend(w + [ord(":")] + list(reversed(w)) + [ord("\n")])
    _, _, necks_cr, _, _, _ = discover_logic(s_cr)
    inf_u, _ = learn_and_eval_logic(s_cr, ord("\n"), necks_cr)
    copy_ok = rev_ok = 0
    for i in range(10):
        L = 8 + i
        inp = [ord(alpha[(i * 11 + j * 5) % 10]) for j in range(L)]
        if inf_u(inp, ord("=")) == inp:
            copy_ok += 1
        if inf_u(inp, ord(":")) == list(reversed(inp)):
            rev_ok += 1

    s_ar = []
    for i in range(1200):
        a = ((i * 73 + 11) % 290) + 1
        b = (((i // 11) * 41 + i * 7 + 3) % 290) + 1
        s_ar.extend(ord(c) for c in f"{a}+{b}={a+b}\n")
        hi, lo = (a + 100, b) if a + 100 >= b else (b, a)
        s_ar.extend(ord(c) for c in f"{hi}-{lo}={hi-lo}\n")
    _, _, necks_ar, _, _, _ = discover_logic(s_ar)
    _, inf_b = learn_and_eval_logic(s_ar, ord("\n"), necks_ar)
    add_ok = sum(
        1 for a, b in [(199999, 1), (9999999, 1), (4829173, 5170827), (12345678, 87654321), (56789, 9876543), (8888888, 1111112)]
        if inf_b([ord(c) for c in str(a)], ord("+"), [ord(c) for c in str(b)]) == [ord(c) for c in str(a + b)]
    )
    sub_ok = sum(
        1 for a, b in [(100000, 1), (10000000, 1), (7003021, 4859178), (98765432, 12345678), (5000000, 4999999), (1234567, 1234567)]
        if inf_b([ord(c) for c in str(a)], ord("-"), [ord(c) for c in str(b)]) == [ord(c) for c in str(a - b)]
    )
    print(f"logic_unseen necks={len(necks_ar)} copy={copy_ok}/10 rev={rev_ok}/10 add_8d={add_ok}/6 sub_8d={sub_ok}/6")

    stmts = (
        b"def add(x, y): return (x + (y + 1)) + [x, y][0]\n"
        b"vals = {k: (v * 2) for k, v in items}\n"
        b"if check([a, b, (c + d)]): total = {a, b}\n"
        b"res = compute(p, [q, r], {s: t})\n"
    ) * 15
    _, _, _, tors, _, _ = discover_logic(list(stmts))
    parts = " ".join(f"{chr(o)}{chr(c)}:{mw}" for o, c, mw in tors)
    print(f"code_torsion pairs={len(tors)} {parts}")


def check_scope_wormhole():
    corpus = (
        b"def add(item, gain):\n    out = item + gain\n    return out\n"
        b"def mul(val, step):\n    res = val * step\n    return res\n"
        b"def mix(left, right):\n    sum = left - right\n    return sum\n"
        b"def shift(offset, scale):\n    grid = offset + scale\n    return grid\n"
    ) * 12
    syms, sym_cnt, _, tors, bg, sidx = discover_logic(list(corpus))
    rec = ord("\n")
    sep = max((s for s in syms if s != rec), key=lambda s: sym_cnt[sidx[s]])
    delims = set()
    sepi, reci = sidx.get(sep, -1), sidx.get(rec, -1)
    for si, s in enumerate(syms):
        cnt = sym_cnt[si]
        if cnt < 2:
            continue
        adj = bg.get((sepi, si), 0) + bg.get((si, sepi), 0) + bg.get((reci, si), 0) + bg.get((si, reci), 0)
        if adj * 4 >= 3 * cnt:
            delims.add(s)
    tor_syms = {x for o, c, _ in tors for x in (o, c)}

    entries = []  # (tok_tuple, indent)
    wind = [0] * len(tors)
    tot_w = 0
    at_start, line_ind = True, 0
    cur, prev = [], []

    def step(s):
        nonlocal tot_w, at_start, line_ind, cur, prev, entries
        was_w = tot_w > 0
        for t, (o, c, _) in enumerate(tors):
            if s == o:
                wind[t] += 1
                tot_w += 1
            elif s == c and wind[t]:
                wind[t] -= 1
                tot_w -= 1
        if s == rec:
            at_start, line_ind, cur, prev = True, 0, [], []
            return
        if at_start:
            if s == sep:
                line_ind += 1
                return
            at_start = False
            entries = [(tok, ind) for tok, ind in entries if ind <= line_ind]
        is_sep, is_tor, is_del = (s == sep), (s in tor_syms), (s in delims)
        if not is_sep and not is_tor and not is_del:
            cur.append(s)
            return
        if cur:
            prev, cur = cur, []
        if not is_sep and prev and (len(prev) >= 2 or was_w or is_tor):
            tk = tuple(prev)
            for idx, (et, ei) in enumerate(entries):
                if et == tk:
                    entries[idx] = (et, min(ei, line_ind))
                    break
            else:
                entries.append((tk, line_ind))
            prev = []

    fn = b"def run(items, scale):\n    zq_grid = items\n    return zq"
    for b in fn:
        step(b)
    bound_in = len(entries)
    recalled, hits = [], 0
    for _ in range(5):
        nxt = None
        for tok, _ in entries:
            if len(tok) > len(cur) and list(tok[: len(cur)]) == cur:
                nxt = tok[len(cur)]
                hits += 1
                break
        recalled.append(chr(nxt))
        step(nxt)
    for b in b"\npass\n":
        step(b)
    print(f"scope_wormhole bound_in={bound_in} recalled=zq{''.join(recalled)} hits={hits} bound_after_unwind={len(entries)}")


if __name__ == "__main__":
    check_torsion_and_kirchhoff()
    check_holarchy()
    check_receptors()
    check_unsupervised_logic()
    check_scope_wormhole()
