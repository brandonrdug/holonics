import sys, collections
for f in sys.argv[1:]:
    traj=collections.defaultdict(dict); src={}
    laps=[]
    for l in open(f,errors='replace'):
        if not l.startswith('HOLD '): continue
        w=l.split(); lap=int(w[1]); laps.append(lap)
        for t in w[2:]:
            u,s,h=t.split(':'); traj[int(u)][lap]=int(h); src[int(u)]=int(s)
    last=max(laps)
    deep=[u for u in traj if src[u]>=10]
    # deep slots over time
    tot=lambda lap,us: sum(traj[u].get(lap,0) for u in us)
    marks=[l for l in (250,300,400,500,600,700,750) if l in laps]
    allslots={l: sum(traj[u].get(l,0) for u in traj) for l in marks}
    print(f.split('/')[-1], 'deep(10+) slots:', ' '.join('%d:%.1fM(%d)'%(l,tot(l,deep)/1e6,sum(1 for u in deep if l in traj[u])) for l in marks), '| all slots', ' '.join('%d:%.0fM'%(l,allslots[l]/1e6) for l in marks))
    exits=[]
    for u in deep:
        ls=sorted(traj[u]); end=ls[-1]
        if end>=last or end<300: continue
        peak=max(traj[u].values()); at_end=traj[u][end]
        before=traj[u].get(end-50, traj[u][ls[0]])
        exits.append((end,src[u],peak,before,at_end))
    if exits:
        fall=sum(1 for e in exits if e[4]<0.8*e[3])
        print('   late deep rests: %d; live sites fell >20%% over the 50 laps before: %d; median at rest / peak %.2f'%(len(exits),fall,sorted(e[4]/e[2] for e in exits)[len(exits)//2]))
