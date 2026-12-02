import re,sys,collections,glob
pat=re.compile(r'(?:(?<=⏎)|^)(\d+) ([+\-]) (\d+) = (\d+)⏎')
probs=set()
files=sys.argv[1:]
for path in files:
    try: text=open(path,encoding='utf-8',errors='replace').read()
    except Exception as e: continue
    for line in text.split('\n'):
        m=re.match(r'\| ([^|]+?:h\d+) \| `(.*?)` \| `(.*?)` \| `(.*?)` \| (yes|no) \|',line)
        if m:
            rid,prompt,ref,written,whole=m.groups()
            hm=re.match(r'(\d+) ([+\-]) (\d+) = $',prompt)
            first=written.split('⏎')[0]
            if hm and first.isdigit() and '⏎' in written: probs.add(('held',int(hm.group(1)),hm.group(2),int(hm.group(3)),first))
            for mm in pat.finditer(written): probs.add(('self',int(mm.group(1)),mm.group(2),int(mm.group(3)),mm.group(4)))
        else:
            for mm in pat.finditer(line.replace('\\n','⏎')+'⏎'): probs.add(('self',int(mm.group(1)),mm.group(2),int(mm.group(3)),mm.group(4)))
probs=[p for p in probs if p[2]=='+' ]
print('unique sums',len(probs), 'whole',sum(1 for k,a,op,b,c in probs if str(a+b)==c))
# place-by-place: for each place k of the true answer (from right), features: s_k = digit sum at k, kinds below
def kinds(a,b):
    A=str(a)[::-1];B=str(b)[::-1];n=max(len(A),len(B))
    ks=[];ss=[]
    for k in range(n):
        s=(int(A[k]) if k<len(A) else 0)+(int(B[k]) if k<len(B) else 0)
        ss.append(s); ks.append('g' if s>=10 else 'p' if s==9 else 'k')
    return ss,ks
ctx=collections.defaultdict(collections.Counter)
for kind,a,op,b,c in probs:
    t=str(a+b)
    if len(c)!=len(t): ctx['LENGTH'][ 'n']+=1; continue
    ss,ks=kinds(a,b)
    # true carry into each place
    carry=[0]
    for k in range(len(ss)): carry.append(1 if ss[k]+carry[k]>=10 else 0)
    for k in range(len(t)):
        tk=int(t[::-1][k]); ck=int(c[::-1][k]); d=(ck-tk+5)%10-5
        below1=ks[k-1] if k>=1 else '-'
        below2=ks[k-2] if k>=2 else '-'
        own=ks[k] if k<len(ks) else 'top'
        key=(own,below1,below2)
        ctx[key]['n']+=1; ctx[key][d]+=1
print('context (own kind, kind one below, kind two below): n, share off by -1, 0, +1, other')
for key in sorted(ctx,key=lambda k:-ctx[k]['n']):
    c=ctx[key]; n=c['n']
    if key=='LENGTH': print(key,n); continue
    if n<8: continue
    oth=n-c[0]-c[1]-c[-1]
    print(key,n,'-1: %.3f'%(c[-1]/n),' 0: %.3f'%(c[0]/n),' +1: %.3f'%(c[1]/n),' other: %.3f'%(oth/n))
