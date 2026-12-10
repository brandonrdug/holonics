"""wave.py: pure-integer reference arithmetic for src/wave/wave.c and programs/wave.c.

Every step uses whole numbers and floor division (no float, no true division, no random draw).
Prints the four deterministic verification lines held by reference/WAVE.txt.
"""

CHAR_BIT = 8
WORD_PLACES = 32
SPAN_PLACES = 64
UNIT = 1 << (CHAR_BIT + (CHAR_BIT >> 1))  # 4096
NONE = (1 << 64) - 1


def wp_cancel(a):
    f, b = a
    c = f if f < b else b
    return (f - c, b - c)


def wp_add(a, b):
    return wp_cancel((a[0] + b[0], a[1] + b[1]))


def wp_flip(a):
    return (a[1], a[0])


def wp_sub(a, b):
    return wp_add(a, wp_flip(b))


def wp_mag(a):
    f, b = a
    return f - b if f >= b else b - f


def wp_dist(a, b):
    d = wp_sub(a, b)
    return d[0] + d[1]


def wp_scale_div(a, num, den):
    f, b = wp_cancel(a)
    if den == 0:
        return (0, 0)
    return ((f * num) // den, (b * num) // den)


def wp_mul_div(a, b, den):
    af, ab = wp_cancel(a)
    bf, bb = wp_cancel(b)
    if den == 0:
        return (0, 0)
    f = af * bf + ab * bb
    bk = af * bb + ab * bf
    if f >= bk:
        return ((f - bk) // den, 0)
    return (0, (bk - f) // den)


def glottal_flow_raw(phase, period, unit):
    open_end = period >> 1
    close_span = period >> ((CHAR_BIT >> 1) - 1)
    if open_end == 0:
        open_end = 1
    if close_span == 0:
        close_span = 1
    close_end = open_end + close_span
    if phase < open_end:
        x = (phase * unit) // open_end
        x2 = (x * x) // unit
        x3 = (x2 * x) // unit
        t1 = x2 + x2 + x2
        t2 = x3 + x3
        return t1 - t2 if t1 > t2 else 0
    if phase < close_end:
        x = ((phase - open_end) * unit) // close_span
        t = unit - x if unit > x else 0
        t2 = (t * t) // unit
        t3 = (t2 * t) // unit
        t1 = t2 + t2 + t2
        t2v = t3 + t3
        return t1 - t2v if t1 > t2v else 0
    return 0


def glottal_pulse(phase, period, unit):
    if period == 0:
        return (0, 0)
    p = phase % period
    prev = p - 1 if p else period - 1
    cur = glottal_flow_raw(p, period, unit)
    prv = glottal_flow_raw(prev, period, unit)
    d = wp_cancel((cur, prv))
    return wp_scale_div(d, CHAR_BIT, 1)


def schur_parcor(seg, order, unit):
    n = len(seg)
    half = n >> 1 or 1
    wseg = [wp_scale_div(seg[i], i if i < half else (n - 1 - i), half) for i in range(n)]
    R = []
    for lag in range(order + 1):
        sf = 0
        sb = 0
        for i in range(lag, n):
            af, ab = wseg[i]
            bf, bb = wseg[i - lag]
            sf += af * bf + ab * bb
            sb += af * bb + ab * bf
        peak = sf if sf > sb else sb
        while peak >> (SPAN_PLACES - CHAR_BIT):
            peak >>= 1
            sf >>= 1
            sb >>= 1
        R.append(wp_cancel((sf, sb)))
    r0 = R[0][0]
    if r0 < SPAN_PLACES:
        return [(0, 0)] * order
    R[0] = (R[0][0] + (r0 >> CHAR_BIT) + SPAN_PLACES, R[0][1])
    u = R[1:]
    v = R[:-1]
    k_out = [(0, 0)] * order
    max_k = unit - (unit >> (CHAR_BIT - 1))
    for m in range(order):
        v0 = wp_cancel(v[0])
        if v0[0] == 0:
            break
        u0 = wp_cancel(u[0])
        km = wp_scale_div(u0, unit, v0[0])
        km = (km[0] if km[0] <= max_k else max_k, km[1] if km[1] <= max_k else max_k)
        k_out[m] = km
        rem = order - m - 1
        nu = [wp_sub(u[j + 1], wp_mul_div(km, v[j + 1], unit)) for j in range(rem)]
        nv = [wp_sub(v[j], wp_mul_div(km, u[j], unit)) for j in range(rem)]
        u, v = nu, nv
    return k_out


def kl_analyze_one(x, k, unit, b_state):
    f = wp_cancel(x)
    carry = f
    for m in range(len(k)):
        old_b = b_state[m]
        f_next = wp_sub(f, wp_mul_div(k[m], old_b, unit))
        b_next = wp_sub(old_b, wp_mul_div(k[m], f, unit))
        b_state[m] = carry
        carry = b_next
        f = f_next
    return f


def kl_synth_one(exc, k, unit, b_state):
    f = wp_cancel(exc)
    for m in range(len(k) - 1, -1, -1):
        f = wp_add(f, wp_mul_div(k[m], b_state[m], unit))
    x_out = f
    kl_analyze_one(x_out, k, unit, b_state)
    return x_out


def check_kl_and_glottal():
    n, order = 128, 6
    seg = []
    prev1 = (0, 0)
    prev2 = (0, 0)
    for t in range(n):
        g = glottal_pulse(t, 32, UNIT)
        y = wp_add(g, wp_scale_div(prev1, 5, 8))
        y = wp_sub(y, wp_scale_div(prev2, 1, 4))
        seg.append(y)
        prev2, prev1 = prev1, y
    k = schur_parcor(seg, order, UNIT)
    passive = 1 if all(wp_mag(km) < UNIT for km in k) else 0
    b_an = [(0, 0)] * order
    b_sy = [(0, 0)] * order
    max_err = 0
    for s in seg:
        res = kl_analyze_one(s, k, UNIT, b_an)
        rec = kl_synth_one(res, k, UNIT, b_sy)
        d = wp_dist(s, rec)
        if d > max_err:
            max_err = d
    dc = (0, 0)
    for p in range(48):
        dc = wp_add(dc, glottal_pulse(p, 48, UNIT))
    print(f"kl_passive passive={passive} max_roundtrip_err={max_err} glottal_dc={wp_mag(dc)} k0={k[0][0]}:{k[0][1]}")


def lag_corr(x, unit):
    n = len(x)
    probe = 1 << (CHAR_BIT + CHAR_BIT + 1)
    if probe > n:
        probe = n
    max_lag = SPAN_PLACES
    if max_lag >= probe:
        max_lag = probe - 1 if probe > 1 else 0
    mean_x = sum(x) // n
    uf, ub = [], []
    e0 = 0
    for i in range(probe):
        f, b = wp_cancel((x[i], mean_x))
        uf.append(f)
        ub.append(b)
        e0 += (f + b) * (f + b)
    if e0 == 0:
        return [0] * max_lag
    corr = []
    for lane in range(max_lag):
        lag = lane + 1
        s = 0
        d = 0
        for i in range(lag, probe):
            s += uf[i] * uf[i - lag] + ub[i] * ub[i - lag]
            d += uf[i] * ub[i - lag] + ub[i] * uf[i - lag]
        corr.append(((s - d) * unit) // e0 if s > d else 0)
    return corr


def find_sharp_peak(corr, thresh):
    start = CHAR_BIT >> 1
    max_pk = 0
    for i in range(start, len(corr) - 1):
        if corr[i] > corr[i - 1] and corr[i] > corr[i + 1] and corr[i] > max_pk:
            max_pk = corr[i]
    if max_pk <= thresh:
        return 0
    need = (max_pk * 3) // 4
    if need < thresh:
        need = thresh
    for i in range(start, len(corr) - 1):
        if corr[i] > corr[i - 1] and corr[i] > corr[i + 1] and corr[i] >= need:
            return i + 1
    return 0


def discover_manifold(x, unit):
    corr = lag_corr(x, unit)
    corr1 = corr[0] if corr else 0
    if corr1 < (unit >> (CHAR_BIT >> 1)):
        return (0, 0, 0, corr1)
    p1 = find_sharp_peak(corr, corr1 >> 1)
    probe = min(len(x), 1 << (CHAR_BIT + CHAR_BIT + 1))
    if p1 and probe // p1 > CHAR_BIT:
        n_rows = probe // p1
        rows = [sum(x[r * p1 : (r + 1) * p1]) for r in range(n_rows)]
        rc = lag_corr(rows, unit)
        p2 = find_sharp_peak(rc, unit >> (CHAR_BIT >> 1))
        if p2:
            return (2, p1, p1 * p2, corr1)
    return (1, 0, 0, corr1)


def coarsen_2d(fr, w, h, st):
    cw, ch = w // st, h // st
    area = st * st
    out = []
    for r in range(ch):
        for c in range(cw):
            s = 0
            for dr in range(st):
                base = (r * st + dr) * w + c * st
                for dc in range(st):
                    s += fr[base + dc]
            out.append((s // area, 0))
    return out


def tlm_upsample_lock(coarse, cw, ch, w, h, st, peak, lock_passes):
    field = [0] * (w * h)
    span_2 = st << 1
    max_r = (ch - 1) * span_2
    max_c = (cw - 1) * span_2
    for r in range(h):
        nr = (r << 1) + 1
        nr = nr - st if nr > st else 0
        if nr > max_r:
            nr = max_r
        r0 = nr // span_2
        fr = nr - r0 * span_2
        r1 = r0 + 1 if r0 + 1 < ch else r0
        for c in range(w):
            nc = (c << 1) + 1
            nc = nc - st if nc > st else 0
            if nc > max_c:
                nc = max_c
            c0 = nc // span_2
            fc = nc - c0 * span_2
            c1 = c0 + 1 if c0 + 1 < cw else c0
            v00 = coarse[r0 * cw + c0][0]
            v01 = coarse[r0 * cw + c1][0]
            v10 = coarse[r1 * cw + c0][0]
            v11 = coarse[r1 * cw + c1][0]
            top = v00 * (span_2 - fc) + v01 * fc
            bot = v10 * (span_2 - fc) + v11 * fc
            field[r * w + c] = (top * (span_2 - fr) + bot * fr) // (span_2 * span_2)
    sm = field[:]
    for r in range(1, h - 1):
        for c in range(1, w - 1):
            idx = r * w + c
            avg4 = (field[idx - 1] + field[idx + 1] + field[idx - w] + field[idx + w]) // 4
            sm[idx] = (field[idx] * 3 + avg4) // 4
    saddle = (peak >> 1) - (peak >> ((CHAR_BIT >> 1) - 1))
    if saddle == 0:
        saddle = 1
    hi_span = peak - saddle if peak > saddle else 1
    out = [0] * (w * h)
    for i, x in enumerate(sm):
        for _ in range(lock_passes):
            if x < saddle:
                x = (x * x) // saddle
            else:
                d = peak - x if peak > x else 0
                x = peak - (d * d) // hi_span
        out[i] = peak if x > peak else x
    return out


def check_discover_and_cavity():
    W, H, F, NF = 8, 8, 64, 24
    frames = [0] * (NF * F)
    for f in range(NF):
        shape = (f + (f >> 2) + (f >> 3)) % 3
        for r in range(1, H - 1):
            for c in range(1, W - 1):
                if shape == 0:
                    on = (r == 3 or r == 4 or c == 3 or c == 4)
                elif shape == 1:
                    on = (2 <= r <= 5 and 2 <= c <= 5)
                else:
                    on = (2 <= r <= 5 and (c == 3 or c == 4))
                frames[f * F + r * W + c] = 240 if on else 0
    kind, p_row, p_frame, _ = discover_manifold(frames, UNIT)
    st = 2
    cw, ch = W // st, H // st
    dim = cw * ch
    cal = [coarsen_2d(frames[i * F : (i + 1) * F], W, H, st) for i in range(NF)]
    sum_d = 0
    pairs = 0
    for i in range(NF):
        for j in range(i + 1, NF):
            sum_d += sum(wp_dist(cal[i][c], cal[j][c]) for c in range(dim))
            pairs += 1
    stress = (sum_d // pairs) >> 1 or 1
    m_fore, m_back, m_cnt = [], [], []
    for i in range(NF):
        cf = cal[i]
        bk, bh = -1, NONE
        for k in range(len(m_cnt)):
            cnt = m_cnt[k]
            acc = 0
            for j in range(dim):
                lhs = cf[j][0] * cnt + m_back[k][j]
                rhs = cf[j][1] * cnt + m_fore[k][j]
                diff = lhs - rhs if lhs >= rhs else rhs - lhs
                acc += diff // cnt
            if acc < bh:
                bh, bk = acc, k
        if bk == -1 or bh > stress:
            m_fore.append([p[0] for p in cf])
            m_back.append([p[1] for p in cf])
            m_cnt.append(1)
        else:
            for j in range(dim):
                a = wp_add((m_fore[bk][j], m_back[bk][j]), cf[j])
                m_fore[bk][j], m_back[bk][j] = a
            m_cnt[bk] += 1

    # Repair 4x4 center hole on box frame
    hole_in = frames[:F]
    for r in range(2, 6):
        for c in range(2, 6):
            hole_in[r * W + c] = 0
    cf = coarsen_2d(hole_in, W, H, st)
    cr0, cr1, cc0, cc1 = 1, 3, 1, 3
    wt = []
    for r in range(ch):
        for c in range(cw):
            if cr0 <= r < cr1 and cc0 <= c < cc1:
                wt.append(0)
            else:
                rim = (r + 1 >= cr0 and r <= cr1 and c + 1 >= cc0 and c <= cc1)
                wt.append(3 if rim else 1)
    bk, bh = 0, NONE
    for k in range(len(m_cnt)):
        cnt = m_cnt[k]
        acc = 0
        for j in range(dim):
            if wt[j] == 0:
                continue
            lhs = cf[j][0] * cnt + m_back[k][j]
            rhs = cf[j][1] * cnt + m_fore[k][j]
            diff = lhs - rhs if lhs >= rhs else rhs - lhs
            acc += (diff * wt[j]) // cnt
        if acc < bh:
            bh, bk = acc, k
    prof = [wp_cancel((m_fore[bk][j], m_back[bk][j])) for j in range(dim)]
    prof = [(p[0] // m_cnt[bk], p[1] // m_cnt[bk]) for p in prof]
    cav_full = tlm_upsample_lock(prof, cw, ch, W, H, st, 240, 1)
    hole_out = hole_in[:]
    for r in range(2, 6):
        for c in range(2, 6):
            hole_out[r * W + c] = cav_full[r * W + c]
    for _ in range(3):
        nxt = hole_out[:]
        for r in range(2, 6):
            for c in range(2, 6):
                p = r * W + c
                nb = (hole_out[p - 1] + hole_out[p + 1] + hole_out[p - W] + hole_out[p + W]) // 4
                nxt[p] = (cav_full[p] * 3 + nb) // 4
        hole_out = nxt
    err_rep = sum(abs(hole_out[r * W + c] - frames[r * W + c]) for r in range(2, 6) for c in range(2, 6))
    err_blank = sum(frames[r * W + c] for r in range(2, 6) for c in range(2, 6))
    print(f"framed_discover kind={kind} p_row={p_row} p_frame={p_frame} modes={len(m_cnt)} repair_err={err_rep} blank_err={err_blank}")

    txt = b"the cat sat. the dog sat. the fox ran. the owl ran. the cat jumps. the fox sleeps. " * 8
    tkind, _, _, tcorr1 = discover_manifold(list(txt), UNIT)
    print(f"port_discover kind={tkind} corr1={tcorr1}")


class RefPortCavity:
    def __init__(self):
        self.unit = UNIT
        self.max_depth = CHAR_BIT + (CHAR_BIT >> 1)
        self.port_sym = []
        self.port_v = []
        self.v_depth = [0]
        self.v_next = [[]]
        self.v_tot = [0]
        self.v_modes = [[]]
        self.sym_modes = []
        self.faces = {}
        self.act = [0]
        self.modes = []  # (in_list, in_tot, out_list, out_tot)

    def ensure_port(self, sym):
        for i, s in enumerate(self.port_sym):
            if s == sym:
                return i
        idx = len(self.port_sym)
        self.port_sym.append(sym)
        v = len(self.v_depth)
        self.v_depth.append(1)
        self.v_next.append([])
        self.v_tot.append(0)
        self.v_modes.append([])
        self.port_v.append(v)
        self.sym_modes.append([])
        return idx

    def _sadd(self, lst, key, w):
        for i, (k, v) in enumerate(lst):
            if k == key:
                lst[i] = (k, v + w)
                return False
        lst.append((key, w))
        return True

    def _sget(self, lst, key):
        for k, v in lst:
            if k == key:
                return v
        return 0

    def mode_ex(self):
        ex = [0] * len(self.modes)
        for v in self.act:
            dep = self.v_depth[v]
            if dep <= 1:
                continue
            for k in self.v_modes[v]:
                gi = self._sget(self.modes[k][0], v)
                ex[k] += (gi * self.unit * dep) // (self.modes[k][1] + 1)
        return ex

    def flows(self):
        np = len(self.port_sym)
        fl = [0] * np
        fc = [0] * np
        for v in self.act:
            tot = self.v_tot[v]
            if not tot:
                continue
            dep = self.v_depth[v]
            w = 1 << (dep if dep < self.max_depth else self.max_depth)
            for pi, cnt in self.v_next[v]:
                fl[pi] += (w * cnt * self.unit) // tot
        ex = self.mode_ex()
        for k, e in enumerate(ex):
            ot = self.modes[k][3]
            if not e or not ot:
                continue
            for pi, go in self.modes[k][2]:
                fc[pi] += (e * go) // ot
        return fl, fc

    def step(self, sym, learn=True):
        pi = self.ensure_port(sym)
        if learn:
            max_d = max(self.v_depth[v] for v in self.act)
            if max_d > 1:
                mex = self.mode_ex()
                mrev = [0] * len(self.modes)
                for k in self.sym_modes[pi]:
                    go = self._sget(self.modes[k][2], pi)
                    mrev[k] = (go * self.unit) // (self.modes[k][3] + 1)
                bk, bs = -1, 0
                for k in range(len(self.modes)):
                    fwd, rev = mex[k], mrev[k]
                    if not fwd and not rev:
                        continue
                    if not fwd and (len(self.modes[k][2]) > CHAR_BIT or len(self.modes[k][0]) >= WORD_PLACES):
                        continue
                    sc = fwd + fwd + rev + rev + (fwd * rev) // (self.unit >> (CHAR_BIT >> 1))
                    if sc > bs:
                        bs, bk = sc, k
                if bk == -1 or bs < (self.unit >> (CHAR_BIT >> 1)):
                    bk = len(self.modes)
                    self.modes.append(([], 0, [], 0))
                in_e, in_t, out_e, out_t = self.modes[bk]
                for v in self.act:
                    dep = self.v_depth[v]
                    if dep > 1 and dep + 2 >= max_d:
                        if self._sadd(in_e, v, dep):
                            self.v_modes[v].append(bk)
                        in_t += dep
                if self._sadd(out_e, pi, CHAR_BIT >> 1):
                    self.sym_modes[pi].append(bk)
                out_t += CHAR_BIT >> 1
                self.modes[bk] = (in_e, in_t, out_e, out_t)

            for v in self.act:
                self._sadd(self.v_next[v], pi, 1)
                self.v_tot[v] += 1
            pv = self.port_v[pi]
            best_u0, best_dep = -1, NONE
            for u0 in self.act:
                dep = self.v_depth[u0]
                if not u0 or dep >= self.max_depth:
                    continue
                if (u0, pv) not in self.faces and dep < best_dep:
                    best_dep, best_u0 = dep, u0
            if best_u0 != -1:
                tgt = len(self.v_depth)
                self.v_depth.append(self.v_depth[best_u0] + 1)
                self.v_next.append([])
                self.v_tot.append(0)
                self.v_modes.append([])
                self.faces[(best_u0, pv)] = tgt

        pv = self.port_v[pi]
        nxt = [0, pv]
        for u0 in self.act:
            if not u0:
                continue
            nv = self.faces.get((u0, pv))
            if nv is not None and nv not in nxt:
                nxt.append(nv)
        self.act = nxt

    def repair_one(self, left, right):
        self.act = [0]
        for s in left:
            self.step(s, False)
        fl, fc = self.flows()
        sl, sc = sum(fl), sum(fc)
        fwd = [((fl[i] * self.unit) // sl if sl else 0) + ((fc[i] * self.unit) // sc if sc else 0) + 1
               for i in range(len(self.port_sym))]
        best_pi, best_j = 0, 0
        for cand in range(len(self.port_sym)):
            if fwd[cand] <= 1 and len(left) > 0:
                continue
            self.act = [0]
            for s in left:
                self.step(s, False)
            self.step(self.port_sym[cand], False)
            rsup = 1
            for r in range(min(len(right), CHAR_BIT >> 1)):
                fl2, fc2 = self.flows()
                rpi = -1
                for q, sym in enumerate(self.port_sym):
                    if sym == right[r]:
                        rpi = q
                        break
                if rpi == -1:
                    rsup = 0
                    break
                sl2, sc2 = sum(fl2), sum(fc2)
                f1 = (fl2[rpi] * self.unit) // sl2 if sl2 else 0
                f2 = (fc2[rpi] * self.unit) // sc2 if sc2 else 0
                rsup = (rsup * (f1 + f2 + 1)) // (self.unit + 1) + 1
                self.step(right[r], False)
            j = fwd[cand] * rsup
            if j > best_j:
                best_j, best_pi = j, cand
        return self.port_sym[best_pi]


def check_text_transfer_and_repair():
    p = RefPortCavity()
    clauses = [
        ("the cat sat. ", 15), ("the dog sat. ", 15), ("the fox ran. ", 15), ("the owl ran. ", 15),
        ("the cat jumps. ", 8), ("the fox sleeps. ", 8),
    ]
    for cl, reps in clauses:
        for _ in range(reps):
            for ch in cl:
                p.step(ord(ch), True)

    def share(prompt, ch):
        p.act = [0]
        for c in prompt:
            p.step(ord(c), False)
        _, fc = p.flows()
        tot = sum(fc)
        hit = 0
        for i, sym in enumerate(p.port_sym):
            if sym == ord(ch):
                hit = fc[i]
        return (hit * 1000) // tot if tot else 0

    dog_j = share("the dog ", "j")
    dog_r = share("the dog ", "r")
    owl_s = share("the owl ", "s")
    owl_j = share("the owl ", "j")
    r1 = p.repair_one([ord(c) for c in "the ca"], [ord(c) for c in " sat."])
    r2 = p.repair_one([ord(c) for c in "the do"], [ord(c) for c in " sat."])
    print(f"zero_suffix_transfer modes={len(p.modes)} dog_j={dog_j} dog_r={dog_r} owl_s={owl_s} owl_j={owl_j} repair={chr(r1)}{chr(r2)}")


if __name__ == "__main__":
    check_kl_and_glottal()
    check_discover_and_cavity()
    check_text_transfer_and_repair()
