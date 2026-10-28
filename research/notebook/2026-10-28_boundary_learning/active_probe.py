#!/usr/bin/env python3
"""Use a learned response to choose the next boundary experiment.

Design sees only the prior learned A,b,c in results.json. It chooses a probe by
local log det Fisher information, with a fixed effort and sample count. After
selection, the evaluator changes the unknown environment (same static face).
The same blind exponential-response fitter evaluates selected and impulse probes.
"""
import json
from pathlib import Path
import time
import numpy as np
import experiment as e
from probe_design import fit,predict

STEPS=256
TRIALS=32
NOISE=.05


def parameters_from_packet(packet):
    poles,U=np.linalg.eigh(packet.A)
    tau=-e.DT/np.log(poles)
    residues=(U.T@packet.b)*(packet.c@U)
    dc_gains=residues/(1-poles)
    return np.r_[np.log(tau),np.log(dc_gains)]


def pool():
    pulse=np.zeros(STEPS);pulse[0]=1
    held=np.ones(STEPS)
    release=np.r_[np.ones(STEPS//2),np.zeros(STEPS//2)]
    bipolar=np.r_[np.ones(STEPS//2),-np.ones(STEPS//2)]
    def norm(v):return v/np.linalg.norm(v)
    candidates={'impulse':pulse,'sustained':norm(held),
                'charge_release':norm(release),'bipolar':norm(bipolar)}
    for weight in [.05,.1,.2,.35,.5,.65,.8,.9,.95]:
        candidates[f'pulse_and_hold_{weight:g}']=norm(np.sqrt(weight)*pulse+np.sqrt(1-weight)*norm(held))
        candidates[f'pulse_and_release_{weight:g}']=norm(np.sqrt(weight)*pulse+np.sqrt(1-weight)*norm(release))
    return candidates


def information(params,u):
    h=1e-4;J=[]
    for i in range(len(params)):
        d=np.zeros_like(params);d[i]=h
        J.append((predict(params+d,u)-predict(params-d,u))/(2*h))
    J=np.array(J).T
    sign,logdet=np.linalg.slogdet(J.T@J)
    return float(logdet) if sign>0 else -float('inf')


def main():
    start=time.perf_counter();out=Path(__file__).parent/'results'
    source=json.loads((out/'results.json').read_text())['cases'][0]
    prior=e.Packet(np.array(source['learned_A']),np.array(source['learned_b']),np.array(source['learned_c']),'prior')
    params=parameters_from_packet(prior)
    candidates=pool()
    scores={name:information(params,u) for name,u in candidates.items()}
    selected=max(scores,key=scores.get)
    # The changed constitutive parameter occurs ONLY in the environment below.
    env,_=e.two_cell(.16).discretize()
    sigma=NOISE*max(abs(env.impulse(STEPS)))
    test=e.test_drives(np.random.default_rng(e.SEED+999))['new_pulses']
    truth=env.run(test);frozen=prior.run(test)
    designs={'impulse':candidates['impulse'],'selected':candidates[selected]}
    rows=[]
    for trial in range(TRIALS):
        rng=np.random.default_rng(e.SEED+81000+trial)
        noise=rng.normal(0,sigma,(8,STEPS))
        for name,u in designs.items():
            data=env.run(u)+noise
            p,r,score=fit(u,data[:4],data[4:])
            forecast=predict(p,test);err=e.nrmse(forecast,truth)
            slow=1/max(np.exp(p[:r]));rate_err=float(abs(slow/env.slow_rate()-1))
            rows.append({'trial':trial,'design':name,'nrmse':err,'order':r,'rate_error':rate_err,
                         'resolved':bool(err<.05 and rate_err<.1),'parameters':p.tolist()})
    summary={'prior_case':source['name'],'actual_changed_epsilon':.16,'selected_probe':selected,
             'logdet_gain_over_impulse':scores[selected]-scores['impulse'],
             'all_protocol_efforts':[float(8*e.DT*(u@u)) for u in designs.values()],
             'frozen_model_nrmse':e.nrmse(frozen,truth)}
    for name in designs:
        subset=[r for r in rows if r['design']==name]
        summary[name]={'median_nrmse':float(np.median([r['nrmse'] for r in subset])),
                       'resolved':sum(r['resolved'] for r in subset),'trials':TRIALS,
                       'two_mode_count':sum(r['order']==2 for r in subset)}
    summary['paired_selected_wins']=sum(rows[2*i+1]['nrmse']<rows[2*i]['nrmse'] for i in range(TRIALS))
    report={'config':{'steps':STEPS,'noise_fraction':NOISE,'trials':TRIALS},'summary':summary,
            'information_scores':scores,'cases':rows,'elapsed_before_plot':time.perf_counter()-start}
    (out/'active_probe.json').write_text(json.dumps(report,indent=2)+'\n')
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,axes=plt.subplots(1,3,figsize=(14,4.5),constrained_layout=True)
    t=e.DT*np.arange(1,STEPS+1)
    for name,color in [('impulse','#d3722b'),('selected','#007f86')]:
        axes[0].plot(t,designs[name],c=color,label=name)
    axes[0].set(xlabel='Time',ylabel='Drive',title='Probe chosen from learned response');axes[0].legend()
    order=sorted(scores,key=scores.get,reverse=True)[:8]
    axes[1].barh(range(len(order)),[scores[x]-scores['impulse'] for x in order],color='#007f86')
    axes[1].set_yticks(range(len(order)),order,fontsize=7);axes[1].invert_yaxis()
    axes[1].set(xlabel='Log-determinant gain over impulse',title='Expected information at equal effort')
    for i,(name,color) in enumerate([('impulse','#d3722b'),('selected','#007f86')]):
        vals=[r['nrmse'] for r in rows if r['design']==name]
        axes[2].scatter(i+np.linspace(-.13,.13,len(vals)),vals,c=color,alpha=.65)
        axes[2].plot([i-.2,i+.2],[np.median(vals)]*2,c=color,lw=3)
    axes[2].axhline(summary['frozen_model_nrmse'],c='gray',ls=':',label='Frozen prior')
    axes[2].set_xticks([0,1],['Impulse','Chosen probe'])
    axes[2].set(yscale='log',ylabel='Prediction NRMSE',title='Changed medium; 32 new noise trials');axes[2].legend(fontsize=8)
    fig.savefig(out/'active_probe.png',dpi=170);fig.savefig(out/'active_probe.pdf');plt.close(fig)
    print(json.dumps(summary,indent=2),flush=True)
    print(f'finished elapsed_seconds={time.perf_counter()-start:.3f}',flush=True)

if __name__=='__main__':main()
