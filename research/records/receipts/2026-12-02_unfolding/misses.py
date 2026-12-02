import re,sys,collections
path=sys.argv[1]
rows=[]
section=None
for line in open(path,encoding='utf-8'):
    if line.startswith('## '):
        section=line[3:].split(':')[0].strip(); continue
    m=re.match(r'\| ([^|]+?:h\d+) \| `(.*?)` \| `(.*?)` \| `(.*?)` \| (yes|no) \|',line)
    if m:
        rid,prompt,ref,written,whole=m.groups()
        kind=rid.rsplit(':',1)[0]
        ans=written.split('⏎')[0]
        rows.append((section,kind,prompt,ref,ans,whole,written))
def classify(kind,ref,ans):
    if kind.startswith('terrain:sum') or kind.startswith('terrain:difference') or kind.startswith('terrain:product'):
        if not ans.isdigit(): return 'non-digit'
        if len(ans)!=len(ref): return 'length'
        d=[(a,b) for a,b in zip(ref,ans) if a!=b]
        if len(d)==1:
            return 'one digit off by 1' if abs(int(d[0][0])-int(d[0][1]))==1 else 'one digit off by more'
        return f'{len(d)} digits'
    if kind in('code:len','code:count','code:index','code:max','code:sum'):
        try: return 'off by %d'%abs(int(ref)-int(ans))
        except: return 'other'
    return 'other'
by=collections.defaultdict(collections.Counter)
for s,k,p,r,a,w,_ in rows:
    if w=='no':
        by[(s,k)][classify(k,r,a)]+=1
for key in by:
    print(key, dict(by[key]))
