import sys
X=sys.argv[1]
for tag in sys.argv[2:]:
  for kind in ('reverse-lowercase','reverse-capitals','copy-lowercase'):
    c={'item':0,'its other case':0,'copy order':0,'copy order other case':0,'another of the set':0,'other case of the set':0,'other':0,'unwritten':0}
    for b in (0,1,3):
        for l in open(f'{X}/cross_{tag}_b{b}/forms.written',newline='\n'):
            label,e,w,r=l.rstrip('\n').split('\t')
            if label.split(':')[1]!=kind: continue
            items=e.split('\\n')[-1].split(' ')[1:-2]
            ws=w.split('\\n')[0].split(' '); rs=r.split(' ')
            for k,ref in enumerate(rs):
                x=ws[k] if k<len(ws) else ''
                src=items[k] if k<len(items) else None
                if x==ref: c['item']+=1
                elif x=='' : c['unwritten']+=1
                elif x.swapcase()==ref: c['its other case']+=1
                elif src is not None and x==src: c['copy order']+=1
                elif src is not None and x.swapcase()==src: c['copy order other case']+=1
                elif len(x)==1 and x.isalpha() and (x.islower()==ref.islower()): c['another of the set']+=1
                elif len(x)==1 and x.isalpha(): c['other case of the set']+=1
                else: c['other']+=1
    print(tag,kind,' '.join(f"{k}={v}" for k,v in c.items()))
