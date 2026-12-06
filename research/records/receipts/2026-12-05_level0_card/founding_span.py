import sys, collections, urllib.parse
def load(p):
    out=[]
    for l in open(p):
        kv=dict(t.split('=',1) for t in l.rstrip('\n').split('\t')[1:] if '=' in t)
        if kv.get('object')!='contact' or kv.get('standing')!='1': continue
        m=int(kv['mask'],16)
        base=m & ((1<<24)-1)
        special=bin(m>>24).count('1')
        lags=sorted({b//3+1 for b in range(24) if base>>b&1})
        rings=sorted({b%3 for b in range(24) if base>>b&1})
        out.append(dict(uid=int(kv['uid']),desc=urllib.parse.unquote_plus(kv.get('reads','')),depth=bin(base).count('1')+special,base=bin(base).count('1'),special=special,maxlag=max(lags) if lags else 0,born=int(kv['born']),rate=int(kv['rate'])))
    return out
for p in sys.argv[1:]:
    cs=load(p)
    d=collections.Counter(c['depth'] for c in cs)
    ml=collections.Counter(c['maxlag'] for c in cs)
    sp=sum(1 for c in cs if c['special'])
    born=sorted(c['born'] for c in cs)
    print(p, 'standing',len(cs),'depth',dict(sorted(d.items())),'maxlag',dict(sorted(ml.items())),'special',sp,'born<=50',sum(b<=50 for b in born),'born>500',sum(b>500 for b in born), 'mean depth %.2f'%(sum(c['depth'] for c in cs)/len(cs)))
