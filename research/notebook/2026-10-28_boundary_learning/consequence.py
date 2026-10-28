#!/usr/bin/env python3
"""Finite-effort delayed consequences and the finite-observation frontier.

Extends experiment.py; the actuator is OFF for the second half of every control
passage. Energy is capped before the environment is queried. An external target
can consequently be reachable or unreachable in the available time and effort.
"""
import json
from pathlib import Path
import time
import numpy as np
import experiment as e

BUDGET = 1.0
TARGET = .05
GRAIN = 1e-4

def delayed_control(model, environment, total_steps):
    active = total_steps//2
    # u[0:active] is followed by a genuinely unforced interval.
    h = model.impulse(total_steps)[::-1][:active]
    h_true = environment.impulse(total_steps)[::-1][:active]
    norm2 = h@h
    predicted_max = float(np.sqrt(BUDGET/e.DT*norm2))
    true_max = float(np.sqrt(BUDGET/e.DT*(h_true@h_true)))
    chosen = min(TARGET, predicted_max)
    u = np.zeros(total_steps)
    u[:active] = chosen*h/norm2
    y = environment.run(u)
    actual = float(y[-1])
    attainable_target=min(TARGET,true_max)
    effort=float(e.DT*(u@u))
    used_effort_oracle=float(np.sqrt(effort/e.DT*(h_true@h_true)))
    return {
        'time':total_steps*e.DT,'actuation_ends':active*e.DT,
        'budget':BUDGET,'target':TARGET,'predicted_max':predicted_max,
        'true_max':true_max,'commanded_endpoint':chosen,'actual_endpoint':actual,
        'effort':effort,'exactly_unforced_after_release':bool(np.all(u[active:]==0)),
        'predicted_reachable':predicted_max>=TARGET,
        'actually_reachable':true_max>=TARGET,
        'attainable_target_error':abs(actual-attainable_target),
        'normalized_attainable_target_error':abs(actual-attainable_target)/max(attainable_target,GRAIN),
        'achieved_fraction_of_optimal_for_used_effort':actual/used_effort_oracle if used_effort_oracle>0 else 1.,
    },u,y


def frontier():
    env,_=e.two_cell(.2).discretize()
    counts=[8,16,32,64,128,256,512]
    noises=[1e-5,1e-4,1e-3,1e-2,5e-2]
    test=e.test_drives(np.random.default_rng(e.SEED+90))['new_pulses']
    truth=env.run(test)
    impulse=env.impulse(max(counts))
    rows=[]
    for ni,noise in enumerate(noises):
        for count in counts:
            reads=[]
            for seed in range(12):
                rng=np.random.default_rng(e.SEED+10000+ni*1000+count*20+seed)
                sig=impulse[:count]
                trials=sig+rng.normal(0,noise*max(abs(impulse)),(8,count))
                try:
                    model,_,selection=e.fit_packets(trials[:4],trials[4:])
                    err=e.nrmse(model.run(test),truth)
                    rate_err=abs(model.slow_rate()/env.slow_rate()-1)
                    reads.append({'order':selection['selected_order'],'prediction_nrmse':err,
                                  'rate_error':rate_err,'resolved':err<.05 and rate_err<.1})
                except RuntimeError:
                    reads.append({'order':0,'prediction_nrmse':None,'rate_error':None,'resolved':False})
            good=[r['prediction_nrmse'] for r in reads if r['prediction_nrmse'] is not None]
            rows.append({'probe_steps':count,'duration':count*e.DT,'relative_sensor_noise':noise,
                         'resolved_fraction':sum(r['resolved'] for r in reads)/len(reads),
                         'median_prediction_nrmse':float(np.median(good)) if good else None,
                         'trials':reads})
    return counts,noises,rows


def main():
    start=time.perf_counter();out=Path(__file__).parent/'results'
    media=[e.two_cell(q) for q in [.2,.4,.8,1.6]]
    media += [e.chambers(40+s,b) for s in range(3) for b in [.015,.04,.1,.3]]
    cases=[];example=None
    for i,medium in enumerate(media):
        _,detail=e.run_case(medium,e.SEED+i)
        env=detail['environment'];per=[]
        for count in [4,16,64,256]:
            models={'dynamic':detail['learned'],'one_mode_exact_dc':detail['one_dc']}
            read={}
            for name,model in models.items():
                stats,u,y=delayed_control(model,env,count)
                read[name]=stats
                if i==0 and count==64:
                    if example is None:example={}
                    example[name]=(u,y,stats)
            per.append(read)
        cases.append({'name':medium.name,'readings':per})
    dyn=[q['dynamic'] for c in cases for q in c['readings']]
    one=[q['one_mode_exact_dc'] for c in cases for q in c['readings']]
    summary={
        'control_cases':len(dyn),
        'true_reachable':sum(r['actually_reachable'] for r in dyn),
        'true_unreachable':sum(not r['actually_reachable'] for r in dyn),
        'dynamic_feasibility_correct':sum(r['predicted_reachable']==r['actually_reachable'] for r in dyn),
        'one_mode_feasibility_correct':sum(r['predicted_reachable']==r['actually_reachable'] for r in one),
        'maximum_effort':max(r['effort'] for r in dyn),
        'max_dynamic_normalized_endpoint_error':max(r['normalized_attainable_target_error'] for r in dyn),
        'median_dynamic_normalized_endpoint_error':float(np.median([r['normalized_attainable_target_error'] for r in dyn])),
        'median_one_mode_normalized_endpoint_error':float(np.median([r['normalized_attainable_target_error'] for r in one])),
        'min_dynamic_fraction_of_optimal_effort_return':min(r['achieved_fraction_of_optimal_for_used_effort'] for r in dyn),
        'all_controls_unforced_after_release':all(r['exactly_unforced_after_release'] for r in dyn),
    }
    counts,noises,front=frontier()
    report={'budget':BUDGET,'target':TARGET,'grain':GRAIN,'summary':summary,
            'cases':cases,'frontier':front,'elapsed_before_plotting':time.perf_counter()-start}
    (out/'consequence.json').write_text(json.dumps(report,indent=2)+'\n')
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,axes=plt.subplots(1,3,figsize=(15,4.5),constrained_layout=True)
    matrix=np.array([r['resolved_fraction'] for r in front]).reshape(len(noises),len(counts))
    im=axes[0].imshow(matrix,vmin=0,vmax=1,cmap='viridis',aspect='auto',origin='lower')
    axes[0].set_xticks(range(len(counts)),[str(c*e.DT) for c in counts]);axes[0].set_yticks(range(len(noises)),[f'{100*n:g}%' for n in noises])
    axes[0].set(xlabel='Duration of each probe',ylabel='Sensor noise / peak impulse',title='When the hidden slow mode becomes identifiable')
    for j in range(len(noises)):
        for k in range(len(counts)):
            axes[0].text(k,j,f'{matrix[j,k]:.0%}',ha='center',va='center',fontsize=8,color='black' if matrix[j,k]>.55 else 'white')
    fig.colorbar(im,ax=axes[0],label='Success in 12 independent noise trials')
    for name,col in [('dynamic','#007f86'),('one_mode_exact_dc','#d3722b')]:
        u,y,stats=example[name];t=e.DT*np.arange(1,len(y)+1)
        axes[1].plot(t,u,c=col,label=name.replace('_',' '))
        axes[2].plot(t,y,c=col,label=name.replace('_',' '))
    for a in axes[1:]:a.axvline(16,c='gray',ls=':');a.set_xlabel('Time');a.spines[['top','right']].set_visible(False)
    axes[1].set(ylabel='Applied drive',title='Actuator stops halfway; effort budget = 1')
    axes[2].axhline(TARGET,c='black',ls=':',label='Requested endpoint (outside budget)')
    axes[2].axhline(example['dynamic'][2]['true_max'],c='#007f86',ls=':',label='Attainable endpoint at effort 1')
    axes[2].set(ylabel='Actual boundary return',title='An infeasible request returns its attainable boundary')
    axes[2].legend(fontsize=8)
    fig.savefig(out/'consequence_frontier.png',dpi=170)
    fig.savefig(out/'consequence_frontier.pdf')
    plt.close(fig)
    print(json.dumps(summary,indent=2),flush=True)
    print('frontier median errors and resolution:')
    for r in front:
        print(f"noise={r['relative_sensor_noise']:.0e} duration={r['duration']:g} resolved={r['resolved_fraction']:.3f} median_error={r['median_prediction_nrmse']}")
    print(f'finished elapsed_seconds={time.perf_counter()-start:.3f}',flush=True)

if __name__=='__main__':main()
