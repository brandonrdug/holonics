#!/usr/bin/env python3
"""Learn a continuing boundary response, then act through it.

The learner receives noisy impulse returns only. It never receives the medium's
matrix, number of cells, bridge weight, capacities, eigenvalues or mode count.
A reciprocal stable state-space realization is learned by a Hankel realization;
its order is selected from independent repeated boundary measurements.

The ground truth is used only by the exterior environment and the evaluator.
Float arithmetic is intentional in this independent numerical experiment.
Run: uv run --with numpy --with matplotlib python experiment.py
"""
from __future__ import annotations
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import time
import numpy as np

DT = 0.5
OBS_STEPS = 1024
TEST_STEPS = 2048
REPEATS = 8
HANKEL_SIZE = 96
MAX_ORDER = 12
NOISE_FRACTION = 5e-4
SEED = 20261028

@dataclass
class Packet:
    A: np.ndarray
    b: np.ndarray
    c: np.ndarray
    label: str

    def impulse(self, count):
        state = self.b.copy()
        out = np.empty(count)
        for k in range(count):
            out[k] = self.c @ state
            state = self.A @ state
        return out

    def run(self, u):
        state = np.zeros_like(self.b)
        out = np.empty(len(u))
        for k, drive in enumerate(u):
            state = self.A @ state + self.b * drive
            out[k] = self.c @ state
        return out

    def dc(self):
        return float(self.c @ np.linalg.solve(np.eye(len(self.b)) - self.A, self.b))

    def slow_rate(self):
        poles = np.linalg.eigvalsh(self.A)
        return float(-np.log(poles[-1]) / DT)

@dataclass
class Medium:
    name: str
    family: str
    L: np.ndarray
    capacity: np.ndarray
    port: int
    parameter: float

    def discretize(self):
        root_inv = 1 / np.sqrt(self.capacity)
        H = root_inv[:, None] * self.L * root_inv[None, :]
        lam, Q = np.linalg.eigh(H)
        assert lam[0] > 0
        b0 = np.zeros(len(lam)); b0[self.port] = root_inv[self.port]
        poles = np.exp(-DT * lam)
        A = (Q * poles) @ Q.T
        b = Q @ ((-np.expm1(-DT * lam) / lam) * (Q.T @ b0))
        return Packet(A, b, b0, 'environment'), lam


def two_cell(eps):
    return Medium(f'pair_eps_{eps:g}', 'same_static_face',
                  np.array([[2., -eps], [-eps, eps * eps]]),
                  np.ones(2), 0, eps)


def chambers(seed, bridge):
    rng = np.random.default_rng(seed)
    n = 16; L = np.zeros((n, n))
    def edge(i, j, w):
        d = np.zeros(n); d[i] = 1; d[j] = -1
        L[:] += w * np.outer(d, d)
    for start in [0, 8]:
        for k in range(8):
            edge(start+k, start+(k+1)%8, rng.uniform(.6, 1.4))
        edge(start+1, start+5, rng.uniform(.15, .4))
    edge(3, 8, bridge)
    L[0, 0] += 1.0  # the physical connection to a fixed exterior potential
    return Medium(f'chambers_{seed}_bridge_{bridge:g}', 'hidden_bridge', L,
                  rng.uniform(.75, 1.25, n), 12, bridge)


def observe(packet, rng):
    signal = packet.impulse(OBS_STEPS)
    sigma = NOISE_FRACTION * np.max(np.abs(signal))
    trials = signal[None, :] + rng.normal(0, sigma, (REPEATS, OBS_STEPS))
    return trials[:4], trials[4:]


def fit_packets(training, validation, hankel_size=None):
    """Only observed return arrays enter here, with a common instrument clock."""
    g = np.mean(training, axis=0)
    v = np.mean(validation, axis=0)
    noise_var = float(np.mean(np.var(validation, axis=0, ddof=1)) / len(validation))
    size = min(HANKEL_SIZE if hankel_size is None else hankel_size, (len(g)-1)//2)
    idx = np.arange(size)
    H0 = g[idx[:, None] + idx[None, :]]
    H1 = g[idx[:, None] + idx[None, :] + 1]
    values, vectors = np.linalg.eigh(H0)
    take = np.argsort(values)[::-1]
    values, vectors = values[take], vectors[:, take]
    candidates = []
    for r in range(1, min(MAX_ORDER, size) + 1):
        s = values[:r]
        if s[-1] <= 0: break
        U = vectors[:, :r]
        inv = 1 / np.sqrt(s)
        A = inv[:, None] * (U.T @ H1 @ U) * inv[None, :]
        A = (A + A.T) / 2
        poles = np.linalg.eigvalsh(A)
        if poles[0] <= 0 or poles[-1] >= 1:
            continue
        b = np.sqrt(s) * U[0, :]
        model = Packet(A, b, b.copy(), f'learned_order_{r}')
        error = float(np.mean((model.impulse(len(v)) - v)**2))
        candidates.append((r, error, model))
    if not candidates:
        raise RuntimeError('No stable reciprocal realization was identified')
    best = min(e for _, e, _ in candidates)
    # Smallest description within one measured variance-of-the-mean of the
    # best independent validation error; no ground-truth spectrum is used.
    accepted = [(r, e, m) for r, e, m in candidates if e <= best + noise_var]
    order, error, model = min(accepted, key=lambda x: x[0])
    order_one = next((m for r, _, m in candidates if r == 1), None)
    return model, order_one, {
        'selected_order': order, 'validation_mse': error,
        'validation_noise_variance': noise_var,
        'hankel_eigenvalues': values[:MAX_ORDER].tolist(),
        'candidates': [{'order': r, 'mse': e} for r, e, _ in candidates]
    }


def fit_one_mode_with_dc(training, dc):
    """Strong one-state comparator: supplied the exact static response."""
    g = np.mean(training, axis=0)
    step = np.cumsum(g)
    k = np.arange(1, len(g)+1)
    lo, hi = np.log(DT/20), np.log(DT * len(g) * 20)
    for _ in range(3):
        grid = np.linspace(lo, hi, 700)
        aa = np.exp(-DT / np.exp(grid))
        predicted = dc * (-np.expm1(k[None, :] * np.log(aa[:, None])))
        error = np.mean((predicted - step[None, :])**2, axis=1)
        i = int(np.argmin(error))
        lo, hi = grid[max(0, i-1)], grid[min(len(grid)-1, i+1)]
        a = aa[i]
    return Packet(np.array([[a]]), np.array([dc*(1-a)]), np.ones(1), 'one_mode_exact_dc')


def test_drives(rng):
    k = np.arange(TEST_STEPS)
    random_blocks = np.repeat(rng.uniform(-1, 1, (TEST_STEPS+22)//23), 23)[:TEST_STEPS]
    pulses = np.zeros(TEST_STEPS)
    pulses[5:87] = 1; pulses[240:353] = -.7; pulses[800:1111] = .45
    chirp = .65*np.sin(.008*k + .000025*k*k) + .25*np.sin(.15*k)
    return {'random_blocks': random_blocks, 'new_pulses': pulses, 'chirp': chirp}


def nrmse(predicted, truth):
    return float(np.sqrt(np.mean((predicted-truth)**2) / np.mean(truth**2)))


def control(model, environment, steps, target=1.0):
    """Least-effort action from the learned endpoint map; no truth used to act."""
    h = model.impulse(steps)[::-1]
    u = target * h / (h @ h)
    actual = environment.run(u)
    gh = environment.impulse(steps)
    return {'time': steps*DT, 'endpoint': float(actual[-1]),
            'relative_endpoint_error': float(abs(actual[-1]/target - 1)),
            'effort': float(DT*(u@u)),
            'oracle_minimum_effort': float(DT*target**2/(gh@gh)),
            'effort_ratio': float((u@u)*(gh@gh)/target**2)}, u, actual


def run_case(medium, seed):
    environment, lam = medium.discretize()
    rng = np.random.default_rng(seed)
    training, validation = observe(environment, rng)
    learned, one, selection = fit_packets(training, validation)
    dc = environment.dc()
    one_dc = fit_one_mode_with_dc(training, dc)
    models = {'dynamic': learned, 'one_mode_exact_dc': one_dc}
    if one is not None: models['one_mode_hankel'] = one
    drives = test_drives(rng)
    forecasts = {}
    waveforms = {}
    for key, u in drives.items():
        truth = environment.run(u)
        forecasts[key] = {name:nrmse(m.run(u), truth) for name,m in models.items()}
        forecasts[key]['static_exact_dc'] = nrmse(dc*u, truth)
        waveforms[key] = {'drive':u, 'truth':truth,
                         **{name:m.run(u) for name,m in models.items()}}
    controls = {}
    traces = {}
    for steps in [4, 16, 64, 256]:
        controls[str(steps*DT)] = {}
        for name, m in models.items():
            metrics, u, y = control(m, environment, steps)
            controls[str(steps*DT)][name] = metrics
            traces[(steps, name)] = (u, y)
    result = {
        'name': medium.name, 'family': medium.family, 'parameter':medium.parameter,
        'cells':len(medium.capacity), 'exact_dc':dc, 'learned_dc':learned.dc(),
        'true_slow_rate':float(lam[0]), 'learned_slow_rate':learned.slow_rate(),
        'relative_slow_rate_error':float(abs(learned.slow_rate()/lam[0]-1)),
        'selection':selection, 'forecast_nrmse':forecasts, 'controls':controls,
        'learned_A':learned.A.tolist(), 'learned_b':learned.b.tolist(),
        'learned_c':learned.c.tolist(),
    }
    detail = {'medium':medium, 'environment':environment, 'learned':learned,
              'training':training, 'validation':validation, 'waveforms':waveforms,
              'traces':traces, 'one_dc':one_dc}
    return result, detail


def make_plots(out, results, details, perturbation):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size':10, 'axes.spines.top':False,
                         'axes.spines.right':False, 'figure.dpi':160})
    fig, ax = plt.subplots(3, 2, figsize=(12.4, 12.2), constrained_layout=True)
    colors = ['#007f86','#7858a6','#d3722b','#3562ad']
    ts = DT*np.arange(1, OBS_STEPS+1)
    for i, (res, detail) in enumerate(zip(results[:4], details[:4])):
        true = np.cumsum(detail['environment'].impulse(OBS_STEPS))
        pred = np.cumsum(detail['learned'].impulse(OBS_STEPS))
        ax[0,0].plot(ts, true, c=colors[i], label=f"ε={res['parameter']:g}; {res['selection']['selected_order']} modes")
        ax[0,0].plot(ts[::16], pred[::16], '.', c=colors[i], ms=2)
    ax[0,0].axhline(1, c='gray', ls=':', lw=1)
    ax[0,0].set(xlabel='Time', ylabel='Boundary return', title='Same settled face, different learned clocks')
    ax[0,0].legend(fontsize=8)
    rr = results[0]; dd = details[0]; w = dd['waveforms']['new_pulses']
    t = DT*np.arange(1, TEST_STEPS+1)
    ax[0,1].plot(t,w['truth'],c='black',label='Actual medium',lw=2)
    ax[0,1].plot(t,w['dynamic'],c='#007f86',ls='--',label='Learned dynamics')
    ax[0,1].plot(t,w['one_mode_exact_dc'],c='#d3722b',alpha=.8,label='One mode; exact static face')
    ax[0,1].set(xlabel='Time',ylabel='Return',title='New drive, no refitting (ε=0.2)')
    ax[0,1].legend(fontsize=8)
    labels=['Pair '+str(r['parameter']) if r['family']=='same_static_face' else 'Bridge '+str(i-3) for i,r in enumerate(results)]
    dx=np.arange(len(results))
    for name, color, shift in [('dynamic','#007f86',-.2),('one_mode_exact_dc','#d3722b',.2)]:
        vals=[np.mean([f[name] for f in r['forecast_nrmse'].values()]) for r in results]
        ax[1,0].bar(dx+shift,vals,.38,color=color,label=name.replace('_',' '))
    ax[1,0].set_yscale('log');ax[1,0].set_xticks(dx,labels,rotation=70,ha='right',fontsize=7)
    ax[1,0].set(ylabel='Prediction NRMSE',title='Transfer to 16-cell media with hidden bridges')
    ax[1,0].legend(fontsize=8)
    step=256
    for name,color in [('dynamic','#007f86'),('one_mode_exact_dc','#d3722b')]:
        u,y=dd['traces'][(step,name)]
        ax[1,1].plot(DT*np.arange(1,step+1),y,c=color,label=name.replace('_',' '))
    ax[1,1].axhline(1,c='black',ls=':',label='Requested endpoint')
    ax[1,1].set(xlabel='Time',ylabel='Actual boundary response',title='Control computed from learned packet only')
    ax[1,1].legend(fontsize=8)
    p=perturbation
    ax[2,0].plot(t,p['truth'],c='black',lw=2,label='Changed medium')
    ax[2,0].plot(t,p['frozen'],c='#d3722b',label='Old retained packet')
    ax[2,0].plot(t,p['renewed'],c='#007f86',ls='--',label='After new boundary probes')
    ax[2,0].set(xlabel='Time',ylabel='Return',title='Changing bridge: retention must be maintained')
    ax[2,0].legend(fontsize=8)
    for fam,c in [('same_static_face','#007f86'),('hidden_bridge','#7858a6')]:
        selected=[r for r in results if r['family']==fam]
        xx=[r['true_slow_rate'] for r in selected];yy=[r['learned_slow_rate'] for r in selected]
        ax[2,1].scatter(xx,yy,c=c,label=fam.replace('_',' '),s=28)
    limits=[min(r['true_slow_rate'] for r in results)*.8,max(r['true_slow_rate'] for r in results)*1.2]
    ax[2,1].plot(limits,limits,'k:',lw=1)
    ax[2,1].set(xscale='log',yscale='log',xlabel='Actual slow rate',ylabel='Learned slow rate',title='Clock inferred from boundary data')
    ax[2,1].legend(fontsize=8)
    fig.suptitle('A minimal learned boundary object\nNo hidden states or material parameters enter the learner',fontsize=16)
    fig.savefig(out/'boundary_learning.png')
    fig.savefig(out/'boundary_learning.pdf')
    plt.close(fig)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',type=Path,default=Path(__file__).parent/'results')
    args=parser.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    start=time.perf_counter()
    media=[two_cell(e) for e in [.2,.4,.8,1.6]]
    media += [chambers(40+s,b) for s in range(3) for b in [.015,.04,.1,.3]]
    results=[];details=[]
    for i,med in enumerate(media):
        t0=time.perf_counter();res,detail=run_case(med,SEED+i)
        results.append(res);details.append(detail)
        err=np.mean([x['dynamic'] for x in res['forecast_nrmse'].values()])
        ctrl=max(x['dynamic']['relative_endpoint_error'] for x in res['controls'].values())
        print(f"{med.name}: order={res['selection']['selected_order']} forecast={err:.5g} endpoint={ctrl:.5g} gap_error={res['relative_slow_rate_error']:.5g} elapsed_ms={(time.perf_counter()-t0)*1000:.0f}",flush=True)
    # Actual material change: the old inference is kept, then a new series of
    # boundary interactions is allowed. No parameter is passed to the fit.
    old=details[5]
    new_med=chambers(40,.015)
    new_res,new_detail=run_case(new_med,SEED+1000)
    drive=test_drives(np.random.default_rng(SEED+2000))['new_pulses']
    truth=new_detail['environment'].run(drive)
    frozen=old['learned'].run(drive);renewed=new_detail['learned'].run(drive)
    perturb={'truth':truth,'frozen':frozen,'renewed':renewed}
    summary={
        'same_face_max_forecast_nrmse':max(e['dynamic'] for r in results[:4] for e in r['forecast_nrmse'].values()),
        'hidden_bridge_max_forecast_nrmse':max(e['dynamic'] for r in results[4:] for e in r['forecast_nrmse'].values()),
        'max_endpoint_error':max(e['dynamic']['relative_endpoint_error'] for r in results for e in r['controls'].values()),
        'same_face_max_rate_error':max(r['relative_slow_rate_error'] for r in results[:4]),
        'median_dynamic_nrmse':float(np.median([e['dynamic'] for r in results for e in r['forecast_nrmse'].values()])),
        'median_one_mode_dc_nrmse':float(np.median([e['one_mode_exact_dc'] for r in results for e in r['forecast_nrmse'].values()])),
        'median_one_mode_hankel_nrmse':float(np.median([e['one_mode_hankel'] for r in results for e in r['forecast_nrmse'].values()])),
        'median_static_nrmse':float(np.median([e['static_exact_dc'] for r in results for e in r['forecast_nrmse'].values()])),
        'changed_medium_frozen_nrmse':nrmse(frozen,truth),
        'changed_medium_renewed_nrmse':nrmse(renewed,truth),
        'elapsed_seconds_before_plotting':time.perf_counter()-start,
    }
    # These success criteria are declared in this initial source, before the run.
    criteria={
        'same_face_forecasts_below_2_percent':summary['same_face_max_forecast_nrmse'] < .02,
        'hidden_bridge_forecasts_below_5_percent':summary['hidden_bridge_max_forecast_nrmse'] < .05,
        'all_endpoint_errors_below_3_percent':summary['max_endpoint_error'] < .03,
        'same_face_rate_errors_below_10_percent':summary['same_face_max_rate_error'] < .10,
        'new_probes_improve_changed_medium':summary['changed_medium_renewed_nrmse'] < summary['changed_medium_frozen_nrmse']/3,
    }
    report={'configuration':{'dt':DT,'observations_per_probe':OBS_STEPS,'probe_repetitions':REPEATS,
             'test_steps':TEST_STEPS,'hankel_size':HANKEL_SIZE,'maximum_order':MAX_ORDER,
             'noise_fraction':NOISE_FRACTION,'seed':SEED},'summary':summary,'criteria':criteria,'cases':results}
    (args.out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    make_plots(args.out,results,details,perturb)
    print(json.dumps({'summary':summary,'criteria':criteria},indent=2),flush=True)
    print(f"finished elapsed_seconds={time.perf_counter()-start:.3f}",flush=True)

if __name__=='__main__': main()
