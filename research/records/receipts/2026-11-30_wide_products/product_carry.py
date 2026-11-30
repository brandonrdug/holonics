import sys
X=sys.argv[1]
for tag in sys.argv[2:]:
    agg={}
    for b in (0,1,3):
        for l in open(f'{X}/cross_{tag}_b{b}/forms.written',newline='\n'):
            label,e,w,r=l.rstrip('\n').split('\t')
            k=label.split(':')[1]
            if not k.startswith('product-w'): continue
            last=e.split('\\n')[-1]; A,B=last.split('=')[0].split('*'); A=A.strip(); m=int(B)
            if m in (0,1): continue
            ws=w.split('\\n')[0].strip()
            if len(ws)!=len(r): continue
            a=agg.setdefault(k,[0,0,0,0,0])
            digs=[int(c) for c in A[::-1]]
            carry=0
            for p in range(1,len(r)-1):
                # carry into place p from places below
                pass
            c=0; cs=[]
            for p,d in enumerate(digs):
                t=d*m+c; cs.append(c); c=t//10
            for p in range(1,len(r)-1):
                if p>=len(digs): continue
                her=int(ws[::-1][p]); ref=int(r[::-1][p]); nocarry=(digs[p]*m)%10
                a[0]+=1; a[1]+=her==ref; a[2]+=her==nocarry; a[3]+=(her==nocarry and nocarry!=ref)
                a[4]+=(cs[p]==0)
    print(tag,' '.join(f"{k}: interior={v[0]} written={v[1]} as_if_no_carry={v[2]} no_carry_where_carry_differs={v[3]} places_with_no_carry_in={v[4]}" for k,v in sorted(agg.items())))
