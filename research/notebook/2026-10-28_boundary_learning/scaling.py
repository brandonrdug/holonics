#!/usr/bin/env python3
"""Do previously learned local responses compose, without global retraining?"""
import json,time
from pathlib import Path
import numpy as np
import experiment as e
from composition import RegionalSystem,laplacian
from scipy.sparse.linalg import splu
from scipy import sparse

STEPS=512
REPETITIONS=3
SIZES=[2,4,8,16,32]
CONTACT_WEIGHT=.15


def grid_edges(side):
    edges=[]
    for r in range(side):
        for c in range(side):
            i=r*side+c
            if c+1<side:edges.append((i,i+1,CONTACT_WEIGHT))
            if r+1<side:edges.append((i,i+side,CONTACT_WEIGHT))
    return edges


def load_templates():
    source=json.loads((Path(__file__).parent/'results'/'results.json').read_text())['cases'][4:]
    learned=[e.Packet(np.array(c['learned_A']),np.array(c['learned_b']),np.array(c['learned_c']),'retained') for c in source]
    actual=[e.chambers(40+s,b).discretize()[0] for s in range(3) for b in [.015,.04,.1,.3]]
    return learned,actual


def drive_for(count):
    rng=np.random.default_rng(e.SEED+200000+count)
    v=np.repeat(rng.normal(0,.25,((STEPS+15)//16,count)),16,axis=0)[:STEPS]
    v += .1*np.sin(np.arange(STEPS)[:,None]/19+np.arange(count)[None,:]/7)
    return v


def benchmark(packets,edges,drive):
    t=time.perf_counter();system=RegionalSystem(packets,edges);build=time.perf_counter()-t
    runs=[];outputs=None
    for _ in range(REPETITIONS):
        system.reset();t=time.perf_counter();out=system.run(drive);total=time.perf_counter()-t
        runs.append({'total':total,'local':system.local_seconds,'contacts':system.contact_seconds})
        if outputs is None:outputs=out
    median=sorted(runs,key=lambda r:r['total'])[len(runs)//2]
    info={'build_seconds':build,'median_seconds':median['total'],
          'local_seconds':median['local'],'contact_seconds':median['contacts'],
          'state_coordinates':system.state_coordinates,
          'local_operator_scalars':system.local_operator_scalars,
          'port_factor_nonzeros':system.port_factor_nonzeros,
          'read_matches_port':float(np.max(abs(system.read()-out[-1])))}
    return outputs,info


def choose_contact(learned,actual):
    """Choose among geometrically local possible bridges, using learned response."""
    side=8;n=side*side
    ids=np.arange(n)%len(learned)
    lp=[learned[i] for i in ids];ap=[actual[i] for i in ids]
    # Two neighboring blocks, initially joined only along the top row.
    edges=[(i,j,w) for i,j,w in grid_edges(side)
           if not (i%side==side//2-1 and j==i+1)]
    edges.append((side//2-1,side//2,.01))
    source=(side-1)*side;target=n-1
    candidates=[(r*side+side//2-1,r*side+side//2,CONTACT_WEIGHT) for r in range(1,side)]
    # Zero-frequency susceptibility is derived from the learned packets.
    S=np.array([1/p.dc() for p in lp])
    base=sparse.diags(S)+laplacian(n,edges)
    solver=splu(base.tocsc())
    f=np.zeros(n);f[source]=1
    response=solver.solve(f)
    receiver=np.zeros(n);receiver[target]=1
    adjoint=solver.solve(receiver)
    scores=[]
    for i,j,w in candidates:
        h=np.zeros(n);h[i]=1;h[j]=-1
        r=float(h@solver.solve(h))
        gain=-w*(adjoint@h)*(h@response)/(1+w*r)
        scores.append(float(gain))
    selected=int(np.argmax(scores))
    # Now assess all candidate physical joins at identical conductance charge.
    drive=np.zeros((2048,n));drive[:,source]=1
    base_true=RegionalSystem(ap,edges).run(drive)
    all_reads=[];selected_trace=None
    for q,edge in enumerate(candidates):
        full=RegionalSystem(ap,edges+[edge]);y=full.run(drive)
        outcome=float(y[-1,target]);delta=outcome-float(base_true[-1,target])
        all_reads.append({'row':q+1,'predicted_dc_gain':scores[q],
                          'actual_terminal_gain':delta,'actual_terminal_response':outcome})
        if q==selected:selected_trace=y[:,target]
    return {'source_port':source,'target_port':target,'selected_row':selected+1,
            'actual_best_row':int(np.argmax([r['actual_terminal_gain'] for r in all_reads]))+1,
            'before_response':float(base_true[-1,target]),
            'selected_response':all_reads[selected]['actual_terminal_response'],
            'all_candidate_readings':all_reads},(base_true[:,target],selected_trace)


def main():
    out=Path(__file__).parent/'results';start=time.perf_counter()
    learned,actual=load_templates();rows=[]
    for side in SIZES:
        n=side*side;ids=np.arange(n)%len(learned);edges=grid_edges(side);drive=drive_for(n)
        truth,tinfo=benchmark([actual[i] for i in ids],edges,drive)
        pred,pinfo=benchmark([learned[i] for i in ids],edges,drive)
        row={'regions':n,'side':side,'contact_edges':len(edges),
             'nrmse':e.nrmse(pred,truth),'truth':tinfo,'learned':pinfo,
             'speedup':tinfo['median_seconds']/pinfo['median_seconds'],
             'state_reduction':tinfo['state_coordinates']/pinfo['state_coordinates']}
        rows.append(row)
        print(f"regions={n} physical={tinfo['state_coordinates']} retained={pinfo['state_coordinates']} error={row['nrmse']:.6g} speedup={row['speedup']:.3g} full_s={tinfo['median_seconds']:.3g} learned_s={pinfo['median_seconds']:.3g}",flush=True)
    contact,traces=choose_contact(learned,actual)
    report={'configuration':{'steps':STEPS,'dt':e.DT,'repetitions':REPETITIONS,'sizes':SIZES,
                           'contact_weight':CONTACT_WEIGHT,'global_retraining':False},
            'cases':rows,'contact_selection':contact,'elapsed_before_plot':time.perf_counter()-start}
    (out/'scaling.json').write_text(json.dumps(report,indent=2)+'\n')
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,ax=plt.subplots(2,2,figsize=(11.8,8.6),constrained_layout=True)
    count=[r['regions'] for r in rows]
    for key,label,color in [('truth','Full physical interiors','#d3722b'),('learned','Learned interiors','#007f86')]:
        ax[0,0].loglog(count,[r[key]['state_coordinates'] for r in rows],'o-',c=color,label=label)
        ax[0,1].loglog(count,[r[key]['median_seconds'] for r in rows],'o-',c=color,label=label)
    ax[0,0].set(xlabel='Coupled regions',ylabel='Continuing state coordinates',title='Local learned reductions compose');ax[0,0].legend()
    ax[0,1].set(xlabel='Coupled regions',ylabel='Seconds for 512 joined steps',title='Measured CPU time, including contact solves');ax[0,1].legend()
    ax[1,0].semilogx(count,[100*r['nrmse'] for r in rows],'o-',c='#007f86')
    ax[1,0].set(xlabel='Coupled regions',ylabel='Whole-system NRMSE (%)',title='No global retraining at any size')
    rr=contact['all_candidate_readings'];xx=np.arange(len(rr))
    ax[1,1].bar(xx,[r['actual_terminal_gain'] for r in rr],color=['#007f86' if r['row']==contact['selected_row'] else '#b9b6c0' for r in rr])
    ax[1,1].set_xticks(xx,[str(r['row']) for r in rr]);ax[1,1].set(xlabel='Possible bridge row',ylabel='Actual increase at target port',title='A new contact chosen using learned models')
    fig.savefig(out/'scaling.png',dpi=170);fig.savefig(out/'scaling.pdf');plt.close(fig)
    print(json.dumps({'contact_selection':contact},indent=2),flush=True)
    print(f'finished elapsed_seconds={time.perf_counter()-start:.3f}',flush=True)

if __name__=='__main__':main()
