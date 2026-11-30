#!/usr/bin/env -S python3 -I
"""count_tension.py: a ruler that founds the face's count by its tension (the formal thread's chart of November 29 18:05 UTC; the
founding law of October 24, atlas `contact.tension-founds-face`).

    count_tension.py --check
    count_tension.py found BIN BASE UNITS CODEC ROWS OUT

`athena host complete-language read-count-tension` reads, on held rows and at the slopes a state holds, each row's held epochs, the code's
descent covector `g` in the count's ten slopes `kappa` (on 2^-48, nats), its curvature `H` (the face's Fisher information in `kappa`, on
2^-72) and its held code (on 2^-20 bits). The rows split into a founding half (the even rows) and a read half (the odd rows).

`found` steps `kappa` from zero on the founding half by Levenberg-Marquardt, `kappa + (H + mu diag H)^+ g`, each trial written as a state
(`found-count BASE ... OUT/trial/located.txt`) and read again: a step is taken only where the founding half's held code falls, and `mu`
falls after a step taken and rises after one refused. Why not one Newton step from zero, the chart as first sent: on W141b's end the
curvature at zero stood under the covector by four orders (its largest eigenvalue 1.1e-4 a held epoch against a covector of 3e-3, a
condition number of 2e12), so a step from zero ran to kappa near fifty along its first direction, where the count's logarithm no longer
reads as its square. A slope driven under zero is set off. The founding stops where the read half's held code stops falling (resolution
bought by agreement between the halves) or where the founding half's no longer falls, and keeps the last kappa both halves agreed on.
`mu`'s opening and its factor set how fast the steps settle, never where.

Each step's line is printed, and `OUT/located.txt` holds the founded `eta e_1 ... e_10` (`log2 kappa` on 2^-16 bits, `off` where an octave
is off) for `found-count`. Outside the machine; floats at the exterior.
"""
import hashlib
import math
import os
import shutil
import subprocess
import sys

import numpy as np

OCTAVES = 10


def read(d):
    rows = []
    for line in open(f'{d}/count_tension.tsv'):
        w = line.rstrip('\n').split('\t')
        n = int(w[1])
        g = np.array([int(x) for x in w[2:2 + OCTAVES]], dtype=float) / 2.0 ** 48
        h = np.array([int(x) for x in w[2 + OCTAVES:2 + OCTAVES + OCTAVES * OCTAVES]], dtype=float).reshape(OCTAVES, OCTAVES) / 2.0 ** 72
        code = int(w[2 + OCTAVES + OCTAVES * OCTAVES]) / 2.0 ** 20
        rows.append((int(w[0]), n, g, h, code))
    return rows


def half(rows, parity):
    pick = [r for r in rows if r[0] % 2 == parity]
    n = sum(r[1] for r in pick)
    g = sum((r[2] for r in pick), np.zeros(OCTAVES))
    h = sum((r[3] for r in pick), np.zeros((OCTAVES, OCTAVES)))
    code = sum(r[4] for r in pick)
    return n, g, h, code


def lm_step(kappa, g, h, mu):
    """kappa + (H + mu diag H)^+ g, the slopes under zero set off."""
    hs = (h + h.T) / 2
    a = hs + mu * np.diag(np.diag(hs))
    step = np.linalg.lstsq(a, g, rcond=None)[0]
    return np.maximum(kappa + step, 0.0)


def eta_line(kappa):
    return 'eta ' + ' '.join('off' if x <= 0 else str(round(math.log2(x) * 65536)) for x in kappa)


def kappa_of(eta):
    return np.array([0.0 if e == 'off' else 2.0 ** (int(e) / 65536) for e in eta])


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def run(args):
    env = {'HOME': os.environ['HOME'], 'PATH': os.environ['PATH'], 'RAYON_NUM_THREADS': os.environ.get('RAYON_NUM_THREADS', '8')}
    r = subprocess.run(args, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f'COUNT_TENSION STOP {args[3]}: {(r.stdout + r.stderr)[-400:]}')


def read_at(binary, base, units, codec, rows, trial, eta):
    """The tension on the rows at the slopes `eta`, through a state founded from `base`."""
    shutil.rmtree(trial, ignore_errors=True)
    os.makedirs(trial)
    with open(f'{trial}/located.txt', 'w') as f:
        f.write(' '.join(eta) if isinstance(eta, list) else eta)
        f.write('\n')
    loc = f'{trial}/located.txt'
    state = f'{trial}/STATE'
    run([binary, 'host', 'complete-language', 'found-count', base, sha(base), state, loc, sha(loc)])
    run([binary, 'host', 'complete-language', 'read-count-tension', units, sha(units), codec, sha(codec), rows, sha(rows), state, sha(state), f'{trial}/read'])
    os.remove(state)
    rows_read = read(f'{trial}/read')
    return half(rows_read, 0), half(rows_read, 1)


def found(binary, base, units, codec, rows, out):
    os.makedirs(out, exist_ok=True)
    kappa = np.zeros(OCTAVES)
    eta = eta_line(kappa)
    (n0, g0, h0, c0), (n1, g1, h1, c1) = read_at(binary, base, units, codec, rows, f'{out}/trial', eta)
    print(f'COUNT_TENSION_STEP 0 kappa=' + ','.join(f'{x:.4f}' for x in kappa) + f' founding_bits={c0 / n0:.5f} read_bits={c1 / n1:.5f} held_epochs={n0},{n1}', flush=True)
    first = (c0 / n0, c1 / n1)
    mu, factor, refused = 1.0, 3.0, 0
    for step in range(1, 25):
        trial_kappa = lm_step(kappa, g0, h0, mu)
        trial_eta = eta_line(trial_kappa)
        (m0, f0, k0, d0), (m1, f1, k1, d1) = read_at(binary, base, units, codec, rows, f'{out}/trial', trial_eta)
        taken = d0 / m0 < c0 / n0
        print(f'COUNT_TENSION_STEP {step} mu={mu:.3g} kappa=' + ','.join(f'{x:.4f}' for x in trial_kappa) + f' founding_bits={d0 / m0:.5f} read_bits={d1 / m1:.5f} {"taken" if taken else "refused"}', flush=True)
        if not taken:
            mu *= factor
            refused += 1
            if refused > 6:
                break
            continue
        refused = 0
        if d1 / m1 >= c1 / n1:
            print('COUNT_TENSION_STOP the read half no longer falls', flush=True)
            break
        kappa, eta = trial_kappa, trial_eta
        (n0, g0, h0, c0), (n1, g1, h1, c1) = (m0, f0, k0, d0), (m1, f1, k1, d1)
        mu /= factor
    with open(f'{out}/located.txt', 'w') as f:
        f.write(eta + '\n')
        f.write('kappa ' + ' '.join(f'{x:.6f}' for x in kappa) + '\n')
    weight = [sum(kappa[o] * math.exp(-a / 2 ** (o + 1)) for o in range(OCTAVES)) for a in (1, 8, 32, 128, 270, 512)]
    print(f'COUNT_TENSION_FOUNDED ' + eta + f' | founding_bits {first[0]:.5f} -> {c0 / n0:.5f} read_bits {first[1]:.5f} -> {c1 / n1:.5f} a held epoch'
          + ' | K(a) a=1,8,32,128,270,512 ' + ' '.join(f'{x:.3f}' for x in weight), flush=True)


def check():
    # a planted quadratic with its minimum at kappa0 >= 0: Levenberg-Marquardt steps settle on it from zero
    rng = np.random.default_rng(7)
    a = rng.normal(size=(40, OCTAVES))
    h = a.T @ a / 40 + np.eye(OCTAVES) * 0.1
    k0 = np.linspace(0.2, 1.0, OCTAVES)
    kappa, mu = np.zeros(OCTAVES), 1.0
    for _ in range(60):
        g = h @ (k0 - kappa)
        kappa = lm_step(kappa, g, h, mu)
        mu /= 3
    assert np.allclose(kappa, k0, atol=1e-6), kappa
    # a minimum under zero in one octave: that slope is set off
    k1 = k0.copy()
    k1[3] = -0.5
    kappa = np.zeros(OCTAVES)
    kappa = lm_step(kappa, h @ (k1 - kappa), h, 0.0)
    assert kappa[3] == 0.0, kappa
    # the eta line reads back as kappa
    assert np.allclose(kappa_of(eta_line(k0).split()[1:]), k0, rtol=1e-4)
    print('COUNT_TENSION_CONTROLS 3 of 3 hold')


def main():
    if sys.argv[1:2] == ['--check']:
        check()
    elif sys.argv[1:2] == ['found'] and len(sys.argv) == 8:
        found(*sys.argv[2:8])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
