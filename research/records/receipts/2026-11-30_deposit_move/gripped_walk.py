"""A ruler: one gripped walk (grip k a section and standing spread V, both proportional to the rate) against the rate arm's
eight forward reads. State x_s = r x_(s-1) + noise about the bowl's bottom, r = 1 - k; the control stands at its spread V; the
halved arm starts from a draw of the control's spread and has grip k/2 and spread V/2. A state's held price is its square; a mean
state's is the square of the mean. Reads: END at 200 with the mean of states 101..200; END at 600 with the mean of 201..600."""
import numpy as np, sys
def cov(kC, half, n=600):
    k = kC / 2 if half else kC; r = 1 - k; s = np.arange(1, n + 1)
    Vst = 0.5 if half else 1.0
    S, T = np.meshgrid(s, s, indexing='ij')
    return r ** (S + T) * 1.0 + Vst * (r ** np.abs(S - T) - r ** (S + T))   # start variance 1 (the control's)
def reads(kC, half):
    C = cov(kC, half); out = {}
    for name, end, a, b in (('200', 200, 101, 200), ('600', 600, 201, 600)):
        w = np.zeros(600); w[a - 1:b] = 1 / (b - a + 1); e = np.zeros(600); e[end - 1] = 1
        out[name] = (e @ C @ e, w @ C @ w)        # END price, MEAN price, in units of the control's spread V
    return out
meas = {'C': {'200': (1.1537, 1.1489), '600': (1.1448, 1.1328)}, 'R': {'200': (1.1465, 1.1453), '600': (1.1362, 1.1319)}}
best = None
for kC in [1/n for n in (40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 150, 200, 400)]:
    c, r = reads(kC, False), reads(kC, True)
    g = {(a, t): (x[t][0] - x[t][1]) for a, x in (('C', c), ('R', r)) for t in ('200', '600')}
    m = {(a, t): meas[a][t][0] - meas[a][t][1] for a in 'CR' for t in ('200', '600')}
    V = sum(m.values()) / sum(g.values())
    err = sum((V * g[q] - m[q]) ** 2 for q in g) ** .5
    print(f"1/k={1/kC:5.0f}  V={V:.4f}  gaps model {[round(V*g[q],4) for q in g]} measured {[round(m[q],4) for q in g]}  ratio200={g[('R','200')]/g[('C','200')]:.2f} ratio600={g[('R','600')]/g[('C','600')]:.2f}  rms={err:.5f}")
    if best is None or err < best[0]: best = (err, kC, V, c, r)
err, kC, V, c, r = best
print(f"best 1/k={1/kC:.0f} V={V:.4f}")
for t in ('200', '600'):
    print(f" read {t}: END advantage model {V*(c[t][0]-r[t][0]):.4f} measured {meas['C'][t][0]-meas['R'][t][0]:.4f};  MEAN advantage model {V*(c[t][1]-r[t][1]):.4f} measured {meas['C'][t][1]-meas['R'][t][1]:.4f}")
# the bottom each read implies (read minus its modelled spread price), and its fall between the reads
for a, x in (('C', c), ('R', r)):
    b = {t: (meas[a][t][0] - V * x[t][0], meas[a][t][1] - V * x[t][1]) for t in ('200', '600')}
    print(f" {a}: bottom from END {b['200'][0]:.4f} -> {b['600'][0]:.4f} ({b['600'][0]-b['200'][0]:+.4f});  from MEAN {b['200'][1]:.4f} -> {b['600'][1]:.4f} ({b['600'][1]-b['200'][1]:+.4f})")
# what an arm at a quarter of the rate would read (start the same): END advantage over the control and its own gap
def quarter(kC):
    k = kC / 4; rr = 1 - k; s = np.arange(1, 601); S, T = np.meshgrid(s, s, indexing='ij')
    return rr ** (S + T) + 0.25 * (rr ** np.abs(S - T) - rr ** (S + T))
Q = quarter(kC)
for name, end, a, b in (('200', 200, 101, 200), ('600', 600, 201, 600)):
    w = np.zeros(600); w[a - 1:b] = 1 / (b - a + 1)
    print(f" quarter rate, read {name}: END advantage over the control {V*(1-Q[end-1,end-1]):.4f}, its END minus MEAN {V*(Q[end-1,end-1]-w@Q@w):.4f}")
