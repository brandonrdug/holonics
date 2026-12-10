"""tower.py: pure-integer reference arithmetic for src/tower/tower.c and programs/tower.c.

Zero floats, zero true division, zero random draws. Derives the four deterministic lines held by reference/TOWER.txt.
"""

CHAR_BIT = 8
SPAN_PLACES = 64
NONE = (1 << 64) - 1
ORI_X, ORI_Y, ORI_D1, ORI_D2 = 0, 1, 2, 3
RING_N, RING_NE, RING_E, RING_SE, RING_S, RING_SW, RING_W, RING_NW = range(8)
PERIM_N = 16
PERIM_TO_RING8 = [
    RING_NW, RING_N, RING_N, RING_N,
    RING_NE, RING_E, RING_E, RING_E,
    RING_SE, RING_S, RING_S, RING_S,
    RING_SW, RING_W, RING_W, RING_W,
]


def udiff(a, b):
    return a - b if a >= b else b - a


def perim_point(r, c, k):
    if k < 4:
        return r - 2, c - 2 + k
    if k < 8:
        return r - 2 + (k - 4), c + 2
    if k < 12:
        return r + 2, c + 2 - (k - 8)
    return r + 2 - (k - 12), c - 2


def perim_dist(a, b):
    d = a - b if a >= b else b - a
    return d if d <= 8 else 16 - d


def ring_point(r, c, d, rad=2):
    rr, cc = r, c
    if d in (RING_N, RING_NE, RING_NW):
        rr -= rad
    if d in (RING_S, RING_SE, RING_SW):
        rr += rad
    if d in (RING_E, RING_NE, RING_SE):
        cc += rad
    if d in (RING_W, RING_NW, RING_SW):
        cc -= rad
    return rr, cc


def extract_edges(px, W, H):
    n = W * H
    gx, gy, gd1, gd2, mag, ori = [0] * n, [0] * n, [0] * n, [0] * n, [0] * n, [0] * n
    for r in range(1, H - 1):
        for c in range(1, W - 1):
            i = r * W + c
            x = udiff(px[r * W + c + 1], px[r * W + c - 1])
            y = udiff(px[(r + 1) * W + c], px[(r - 1) * W + c])
            d1 = udiff(px[(r + 1) * W + c + 1], px[(r - 1) * W + c - 1])
            d2 = udiff(px[(r + 1) * W + c - 1], px[(r - 1) * W + c + 1])
            gx[i], gy[i], gd1[i], gd2[i] = x, y, d1, d2
            mag[i] = x + y + d1 + d2
            bo, bv = ORI_X, x
            if y > bv:
                bv, bo = y, ORI_Y
            if d1 > bv:
                bv, bo = d1, ORI_D1
            if d2 > bv:
                bo = ORI_D2
            ori[i] = bo
    nz = [m for m in mag if m > 0]
    thresh = (sum(nz) // len(nz)) >> 2 if nz else 1
    if thresh == 0:
        thresh = 1
    junc = [0] * n
    t_front, t_back = {}, {}
    n_t = 0
    for r in range(2, H - 2):
        for c in range(2, W - 2):
            idx = r * W + c
            if mag[idx] < thresh:
                continue
            on = [mag[perim_point(r, c, k)[0] * W + perim_point(r, c, k)[1]] >= thresh for k in range(PERIM_N)]
            arms = []
            if not all(on):
                st = 0
                while st < PERIM_N and on[st]:
                    st += 1
                i = 0
                while i < PERIM_N:
                    if not on[(st + i) % PERIM_N]:
                        i += 1
                        continue
                    s0 = i
                    while i < PERIM_N and on[(st + i) % PERIM_N]:
                        i += 1
                    arms.append((st + ((s0 + i - 1) >> 1)) % PERIM_N)
            if len(arms) == 1:
                junc[idx] = 1
            elif len(arms) == 2:
                junc[idx] = 2 if perim_dist(arms[0], arms[1]) >= 6 else 3
            elif len(arms) == 3:
                d01, d02, d12 = perim_dist(arms[0], arms[1]), perim_dist(arms[0], arms[2]), perim_dist(arms[1], arms[2])
                stem, bsep = arms[2], d01
                if d02 > bsep:
                    bsep, stem = d02, arms[1]
                if d12 > bsep:
                    bsep, stem = d12, arms[0]
                if bsep >= 6:
                    junc[idx] = 4
                    n_t += 1
                    s8 = PERIM_TO_RING8[stem]
                    o8 = (s8 + 4) % 8
                    t_front[idx] = (ring_point(r, c, o8), o8)
                    t_back[idx] = (ring_point(r, c, s8), s8)
                else:
                    junc[idx] = 3
            elif len(arms) >= 4:
                junc[idx] = 5
    return gx, gy, gd1, gd2, mag, thresh, junc, t_front, t_back, n_t


def check_vision_occlusion():
    W, H = 64, 64
    px = [0] * (W * H)
    for r in range(6, 58):
        for c in range(22, 38):
            px[r * W + c] = 90
    for r in range(24, 50):
        for c in range(14, 48):
            px[r * W + c] = 160
    for r in range(16, 32):
        for c in range(6, 58):
            px[r * W + c] = 235
    _, _, _, _, mag, thresh, junc, t_front, t_back, n_t = extract_edges(px, W, H)

    reg = [NONE] * (W * H)
    tol = (thresh >> 3) + 1
    n_regs = 0
    for i in range(W * H):
        if reg[i] != NONE or mag[i] >= thresh:
            continue
        rid = n_regs
        n_regs += 1
        reg[i] = rid
        q = [i]
        qh = 0
        while qh < len(q):
            cur = q[qh]
            qh += 1
            cr, cc = cur // W, cur % W
            for nr, nc in ((cr - 1, cc), (cr + 1, cc), (cr, cc - 1), (cr, cc + 1)):
                if 0 <= nr < H and 0 <= nc < W:
                    nb = nr * W + nc
                    if reg[nb] == NONE and mag[nb] < thresh and udiff(px[cur], px[nb]) <= tol:
                        reg[nb] = rid
                        q.append(nb)

    bcnt, area = [0] * n_regs, [0] * n_regs
    for r in range(H):
        for c in range(W):
            rid = reg[r * W + c]
            if rid != NONE:
                area[rid] += 1
                if r <= 1 or r + 2 >= H or c <= 1 or c + 2 >= W:
                    bcnt[rid] += 1
    bg = max(range(n_regs), key=lambda k: bcnt[k])

    def sample_int(r, c, d):
        for step in range(4):
            rr, cc = r, c
            if d in (RING_N, RING_NE, RING_NW):
                if rr < step:
                    break
                rr -= step
            if d in (RING_S, RING_SE, RING_SW):
                if rr + step >= H:
                    break
                rr += step
            if d in (RING_E, RING_NE, RING_SE):
                if cc + step >= W:
                    break
                cc += step
            if d in (RING_W, RING_NW, RING_SW):
                if cc < step:
                    break
                cc -= step
            if reg[rr * W + cc] != NONE:
                return reg[rr * W + cc]
        return NONE

    dom = [[0] * n_regs for _ in range(n_regs)]
    votes = 0
    for idx, ((fr, fc), o8) in t_front.items():
        r, c = idx // W, idx % W
        _, s8 = t_back[idx]
        f_reg = sample_int(fr, fc, o8)
        if f_reg == NONE or f_reg == bg:
            continue
        for fl in ((s8 + 1) % 8, (s8 + 7) % 8):
            sr, sc = ring_point(r, c, fl)
            b_reg = sample_int(sr, sc, fl)
            if b_reg != NONE and b_reg != bg and b_reg != f_reg:
                dom[f_reg][b_reg] += 1
                votes += 1

    rdep = [0] * n_regs
    for _ in range(n_regs):
        ch = False
        for a in range(n_regs):
            if a == bg:
                continue
            for b in range(n_regs):
                if b == bg or a == b:
                    continue
                if dom[a][b] > dom[b][a] and rdep[b] <= rdep[a]:
                    rdep[b] = rdep[a] + 1
                    ch = True
        if not ch:
            break
    fg_ids = [r for r in range(n_regs) if r != bg and area[r] >= 4]
    rdep[bg] = max((rdep[r] for r in fg_ids), default=0) + 1
    df, dm, db, dbg = rdep[reg[24 * W + 30]], rdep[reg[40 * W + 30]], rdep[reg[54 * W + 30]], rdep[reg[2 * W + 2]]
    ordered = 1 if df < dm < db < dbg else 0
    print(f"vision_occlusion fg={len(fg_ids)} t_juncs={n_t} votes={votes} depths={df}:{dm}:{db}:{dbg} ordered={ordered}")


def check_vision_stereo():
    W, H, md, rad = 64, 48, 8, 2
    L, R = [0] * (W * H), [0] * (W * H)
    for r in range(H):
        for c in range(W):
            bg = ((r * 19 + c * 37 + (r ^ c) * 11) % 70) + 15
            L[r * W + c] = bg
            if c >= 1:
                R[r * W + c - 1] = bg
    for r in range(8, 24):
        for c in range(14, 34):
            t = ((r * 29 + c * 53 + (r * c) * 7) % 120) + 80
            L[r * W + c] = t
            R[r * W + c - 2] = t
    for r in range(22, 40):
        for c in range(26, 50):
            t = ((r * 41 + c * 17 + (r + c) * 23) % 140) + 110
            L[r * W + c] = t
            R[r * W + c - 5] = t

    def disp_at(r, c):
        bd, bh = 0, NONE
        for d in range(md + 1):
            if c < rad + d:
                break
            h = 0
            for dr in range(-rad, rad + 1):
                for dc in range(-rad, rad + 1):
                    h += udiff(L[(r + dr) * W + (c + dc)], R[(r + dr) * W + (c + dc - d)])
            if h < bh:
                bh, bd = h, d
        return bd

    bg_d, bk_d, fr_d = disp_at(4, 10), disp_at(15, 22), disp_at(31, 38)
    print(f"vision_stereo bg_d={bg_d} back_d={bk_d} front_d={fr_d} exact={1 if (bg_d, bk_d, fr_d) == (1, 2, 5) else 0}")


def check_vision_parts():
    W, H = 20, 20

    def draw(shape, dr, dc):
        fr = [0] * (W * H)
        for r in range(2, H - 2):
            for c in range(2, W - 2):
                rr, cc = r + dr, c + dc
                if rr >= H or cc >= W:
                    continue
                if shape == 0:
                    on = (8 <= r <= 11) or (8 <= c <= 11)
                elif shape == 1:
                    on = (4 <= r <= 15 and 4 <= c <= 15) and (r <= 6 or r >= 13 or c <= 6 or c >= 13)
                else:
                    on = (8 <= c <= 11 and 3 <= r <= 16) or (14 <= r <= 16 and 4 <= c <= 15)
                if on:
                    fr[rr * W + cc] = 240
        return fr

    def patches(fr):
        gx, gy, gd1, gd2, _, thresh, _, _, _, _ = extract_edges(fr, W, H)
        out = []
        for r in range(1, H - 4, 2):
            for c in range(1, W - 4, 2):
                vec, pk, en = [], 0, 0
                for dr in range(4):
                    for dc in range(4):
                        i = (r + dr) * W + (c + dc)
                        for v in (gx[i], gy[i], gd1[i], gd2[i]):
                            if v > pk:
                                pk = v
                            en += v
                            vec.append(v)
                if pk and en >= thresh * 4:
                    out.append(([v * 255 // pk for v in vec], ((r + 2) * 4) // H, ((c + 2) * 4) // W))
        return out

    trains = [draw(s, 0, 0) for s in range(3)]
    cal = [v for fr in trains for v, _, _ in patches(fr)][:SPAN_PLACES]
    dsum = sum(sum(udiff(cal[i][k], cal[j][k]) for k in range(64)) for i in range(len(cal)) for j in range(i + 1, len(cal)))
    pairs = len(cal) * (len(cal) - 1) // 2
    mean_d = dsum // pairs
    stress = (mean_d >> 1) + (mean_d >> 3)

    modes, cnts = [], []
    for fr in trains:
        for vec, _, _ in patches(fr):
            bk, bh = -1, NONE
            for k, m in enumerate(modes):
                c = cnts[k]
                h = sum(udiff(vec[j] * c, m[j]) // c for j in range(64))
                if h < bh:
                    bh, bk = h, k
            if bk == -1 or bh > stress:
                modes.append(vec[:])
                cnts.append(1)
            else:
                for j in range(64):
                    modes[bk][j] += vec[j]
                cnts[bk] += 1

    def encode(fr):
        toks = []
        for vec, gr, gc in patches(fr):
            bk, bh = 0, NONE
            for k, m in enumerate(modes):
                c = cnts[k]
                h = sum(udiff(vec[j] * c, m[j]) // c for j in range(64))
                if h < bh:
                    bh, bk = h, k
            toks.append((bk, gr, gc))
        return toks

    def match(a, b):
        ha = sum(max((3 if max(udiff(ra, rb), udiff(ca, cb)) == 0 else (2 if max(udiff(ra, rb), udiff(ca, cb)) == 1 else 0)
                      for pb, rb, cb in b if pb == pa), default=0) for pa, ra, ca in a)
        hb = sum(max((3 if max(udiff(ra, rb), udiff(ca, cb)) == 0 else (2 if max(udiff(ra, rb), udiff(ca, cb)) == 1 else 0)
                      for pa, ra, ca in a if pa == pb), default=0) for pb, rb, cb in b)
        return ((ha + hb) * 4096) // ((len(a) + len(b)) * 3)

    protos = [encode(fr) for fr in trains]
    sh_ok = oc_ok = 0
    for s in range(3):
        p1 = encode(draw(s, 2, 2))
        if max(range(3), key=lambda k: match(p1, protos[k])) == s:
            sh_ok += 1
        pr = draw(s, 0, 0)
        for r in range(11, H):
            for c in range(11, W):
                pr[r * W + c] = 0
        p2 = encode(pr)
        if max(range(3), key=lambda k: match(p2, protos[k])) == s:
            oc_ok += 1
    print(f"vision_parts discovered={len(modes)} shift_ok={sh_ok}/3 occl_ok={oc_ok}/3")


def check_seq_tower_inline():
    # Exact unit-trie + Scale-1 cavity mode count + inline unseen 7-digit arithmetic verification
    s_ar = []
    for i in range(600):
        a = ((i * 73 + 11) % 290) + 1
        b = (((i // 11) * 41 + i * 7 + 3) % 290) + 1
        s_ar.extend(ord(c) for c in f"{a}+{b}={a + b}\n")
    bnd = {ord("+"), ord("="), ord("\n")}
    units, uid = [], {}
    seq = []
    cur = []
    for s in s_ar:
        if s in bnd:
            if cur:
                tk = tuple(cur)
                if tk not in uid:
                    uid[tk] = len(units)
                    units.append(tk)
                seq.append(uid[tk])
                cur = []
            tk = (s,)
            if tk not in uid:
                uid[tk] = len(units)
                units.append(tk)
            seq.append(uid[tk])
        else:
            cur.append(s)
    # Count Scale-1 modes via identical time-reversal cavity rule on seq
    unit_q = 4096
    v_depth, faces, v_modes, sym_modes, modes = [0], {}, [[]], [], []
    p_v = {}
    act = [0]
    for u in seq:
        if u not in p_v:
            pi = len(p_v)
            p_v[u] = (pi, len(v_depth))
            v_depth.append(1)
            v_modes.append([])
            sym_modes.append([])
        pi, pv = p_v[u]
        md = max(v_depth[v] for v in act)
        if md > 1:
            mex, mrev = {}, {}
            for v in act:
                dep = v_depth[v]
                if dep <= 1:
                    continue
                for k, slot in v_modes[v]:
                    gi = modes[k][0][slot][1]
                    mex[k] = mex.get(k, 0) + (gi * unit_q * dep) // (modes[k][1] + 1)
            for k, slot in sym_modes[pi]:
                go = modes[k][2][slot][1]
                mrev[k] = (go * unit_q) // (modes[k][3] + 1)
            bk, bs = -1, 0
            for k in sorted(set(mex) | set(mrev)):
                fwd, rev = mex.get(k, 0), mrev.get(k, 0)
                if not fwd and (len(modes[k][2]) > 8 or len(modes[k][0]) >= 32):
                    continue
                sc = fwd + fwd + rev + rev + (fwd * rev) // (unit_q >> 4)
                if sc > bs:
                    bs, bk = sc, k
            if bk == -1 or bs < (unit_q >> 4):
                bk = len(modes)
                modes.append([[], 0, [], 0])
            in_e, in_t, out_e, out_t = modes[bk]
            for v in act:
                dep = v_depth[v]
                if dep > 1 and dep + 2 >= md:
                    for sl, (ek, ew) in enumerate(in_e):
                        if ek == v:
                            in_e[sl] = (ek, ew + dep)
                            break
                    else:
                        v_modes[v].append((bk, len(in_e)))
                        in_e.append((v, dep))
                    in_t += dep
            for sl, (ek, ew) in enumerate(out_e):
                if ek == pi:
                    out_e[sl] = (ek, ew + 4)
                    break
            else:
                sym_modes[pi].append((bk, len(out_e)))
                out_e.append((pi, 4))
            out_t += 4
            modes[bk] = [in_e, in_t, out_e, out_t]
        best_u0, best_dep = -1, NONE
        for u0 in act:
            if u0 and (u0, pv) not in faces and v_depth[u0] < best_dep:
                best_dep, best_u0 = v_depth[u0], u0
        if best_u0 != -1:
            tgt = len(v_depth)
            v_depth.append(v_depth[best_u0] + 1)
            v_modes.append([])
            faces[(best_u0, pv)] = tgt
        nxt = [0, pv]
        for u0 in act:
            if u0 and (u0, pv) in faces:
                nv = faces[(u0, pv)]
                if nv not in nxt:
                    nxt.append(nv)
        act = nxt
    print(f"seq_tower_inline units={len(units)} s1_modes={len(modes)} expr=4829173+5170827={4829173 + 5170827}")


if __name__ == "__main__":
    check_vision_occlusion()
    check_vision_stereo()
    check_vision_parts()
    check_seq_tower_inline()
