#!/usr/bin/env python3
"""Equal-effort impulse versus sustained probing with the same response fitter.

The model family is one or two passive exponential modes. The two-mode capacity
was motivated by the clean-data experiment; no medium parameter enters the fit.
Both protocols use 8 repeated trials, 256 samples, the same instrument noise and
exactly the same input effort. Rank is chosen by BIC from independent validation
returns. New-pulse prediction is evaluated without further fitting.
"""
import json
from pathlib import Path
import time
import numpy as np
from scipy.optimize import least_squares
from scipy.signal import lfilter
import experiment as e

STEPS=256
NOISE=.05
TRIALS=24


def predict(params,u):
    r=len(params)//2
    tau=np.exp(params[:r]);gains=np.exp(params[r:])
    out=np.zeros(len(u))
    for t,g in zip(tau,gains):
        a=np.exp(-e.DT/t)
        out += g*lfilter([1-a],[1,-a],u)
    return out


def fit(u,train,val):
    y=train.mean(axis=0);v=val.mean(axis=0)
    variance=float(np.var(val,axis=0,ddof=1).mean()/len(val))
    candidates=[]
    lower_tau=e.DT/50;upper_tau=e.DT*len(u)*100
    for rank in [1,2]:
        fitted=[]
        for shift in [-1.,0.,1.]:
            if rank==1:
                times=np.array([np.sqrt(e.DT*len(u))*np.exp(shift)])
            else:
                times=np.array([e.DT*np.exp(shift), e.DT*len(u)/3*np.exp(shift)])
            p0=np.r_[np.log(times),np.full(rank,np.log(1/rank))]
            fit=least_squares(lambda p:predict(p,u)-y,p0,
                bounds=(np.r_[np.full(rank,np.log(lower_tau)),np.full(rank,-12.)],
                        np.r_[np.full(rank,np.log(upper_tau)),np.full(rank,8.)]),
                max_nfev=400,ftol=1e-10,xtol=1e-10,gtol=1e-10)
            fitted.append(fit)
        fitted=min(fitted,key=lambda f:np.sum(f.fun**2))
        prediction=predict(fitted.x,u)
        score=float(np.sum((prediction-v)**2)/variance+2*rank*np.log(len(v)))
        candidates.append((score,rank,fitted.x))
    score,rank,p=min(candidates,key=lambda q:q[0])
    return p,rank,score


def main():
    start=time.perf_counter();out=Path(__file__).parent/'results'
    env,_=e.two_cell(.2).discretize()
    impulse=np.zeros(STEPS);impulse[0]=1
    sustained=np.full(STEPS,1/np.sqrt(STEPS))
    drives={'impulse':impulse,'sustained':sustained}
    sigma=NOISE*max(abs(env.impulse(STEPS)))
    test=e.test_drives(np.random.default_rng(e.SEED+90))['new_pulses']
    truth=env.run(test)
    rows=[];examples={}
    for trial in range(TRIALS):
        rng=np.random.default_rng(e.SEED+70000+trial)
        noise=rng.normal(0,sigma,(8,STEPS))
        for name,u in drives.items():
            true=env.run(u)
            measured=true+noise
            p,rank,score=fit(u,measured[:4],measured[4:])
            pred=predict(p,test)
            err=e.nrmse(pred,truth)
            slow=1/max(np.exp(p[:rank]))
            rate_err=float(abs(slow/env.slow_rate()-1))
            rows.append({'trial':trial,'probe':name,'effort_total':float(8*e.DT*(u@u)),
                'order':rank,'nrmse':err,'rate_error':rate_err,'resolved':bool(err<.05 and rate_err<.1),
                'bic':score,'log_parameters':p.tolist()})
            if trial==0:examples[name]={'data':measured.mean(axis=0),'truth':true,'prediction':pred}
    summary={}
    for name in drives:
        sel=[r for r in rows if r['probe']==name]
        summary[name]={'median_nrmse':float(np.median([r['nrmse'] for r in sel])),
                       'resolved':sum(r['resolved'] for r in sel),'trials':TRIALS,
                       'two_modes_selected':sum(r['order']==2 for r in sel),
                       'effort':sel[0]['effort_total']}
    a=np.array([r['nrmse'] for r in rows if r['probe']=='impulse'])
    b=np.array([r['nrmse'] for r in rows if r['probe']=='sustained'])
    summary['paired_sustained_wins']=int(np.sum(b<a))
    report={'config':{'steps':STEPS,'dt':e.DT,'sensor_noise_fraction':NOISE,'trials':TRIALS},
            'summary':summary,'cases':rows,'elapsed_before_plot':time.perf_counter()-start}
    (out/'probe_design.json').write_text(json.dumps(report,indent=2)+'\n')
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,ax=plt.subplots(1,2,figsize=(11.5,4.5),constrained_layout=True)
    for i,(name,c) in enumerate([('impulse','#d3722b'),('sustained','#007f86')]):
        vals=[r['nrmse'] for r in rows if r['probe']==name]
        xx=np.full(len(vals),i)+np.linspace(-.12,.12,len(vals))
        ax[0].scatter(xx,vals,c=c,alpha=.7)
        ax[0].plot([i-.2,i+.2],[np.median(vals)]*2,c=c,lw=3)
    ax[0].set_xticks([0,1],['Impulse','Sustained'])
    ax[0].set(yscale='log',ylabel='New-drive prediction NRMSE',title='Same effort and sensor; different temporal placement')
    ax[0].axhline(.05,c='gray',ls=':')
    t=e.DT*np.arange(1,e.TEST_STEPS+1)
    ax[1].plot(t,truth,'k',lw=2,label='Actual return')
    for name,c in [('impulse','#d3722b'),('sustained','#007f86')]:
        ax[1].plot(t,examples[name]['prediction'],c=c,ls='--',label='Learned from '+name)
    ax[1].set(xlabel='Time',ylabel='Return',title='Unseen drive after 5%-noise probing (trial 0)')
    ax[1].legend(fontsize=8)
    fig.savefig(out/'probe_design.png',dpi=170);fig.savefig(out/'probe_design.pdf');plt.close(fig)
    print(json.dumps(summary,indent=2),flush=True)
    print(f'finished elapsed_seconds={time.perf_counter()-start:.3f}',flush=True)

if __name__=='__main__':main()
