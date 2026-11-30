import numpy as np, sys
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from ruler_word import tables, codec, share
by = codec('XB/CODEC'); t = tables('XB/STATE.600')
cap = [by[b] for b in range(65, 91)]; low = [by[b] for b in range(97, 123)]; dig = [by[b] for b in range(48, 58)]; bro = [by[ord(c)] for c in '([{']
for ti, name in enumerate(['enc', 'before', 'after']):
    E = t[ti]; c = E[low].mean(0) - E[cap].mean(0)
    P = E[cap] + c
    cosn = np.mean([P[k] @ E[low[k]] / np.linalg.norm(P[k]) / np.linalg.norm(E[low[k]]) for k in range(26)])
    lanes = [np.linalg.norm(c[i*32:(i+1)*32]) / np.mean(np.linalg.norm(E[cap][:, i*32:(i+1)*32], axis=1)) for i in range(7)]
    inside = share(c, E[dig + cap + bro])
    print(f'{name}: capital row norm {np.linalg.norm(E[cap],axis=1).mean():.2f} lowercase {np.linalg.norm(E[low],axis=1).mean():.2f} case vector {np.linalg.norm(c):.2f}; case vector inside the rows copy was shown on {inside:.2f}; planted row against her own lowercase row cos {cosn:.2f}; case vector over a capital row by lane ' + ' '.join(f'{v:.2f}' for v in lanes))
