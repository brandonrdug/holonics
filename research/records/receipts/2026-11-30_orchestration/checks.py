from fractions import Fraction as F
import itertools, math
# 1. Bailey-Crandall: hex digits of pi from the driven remainder x_n = 16 x_{n-1} + p(n)/q(n) mod 1
def p(n): return 120*n*n-89*n+16
def q(n): return 512*n**4-1024*n**3+712*n**2-206*n+21
# term check: 4/(8k+1)-2/(8k+4)-1/(8k+5)-1/(8k+6) == p(k+1)/q(k+1)
for k in range(6):
    t=F(4,8*k+1)-F(2,8*k+4)-F(1,8*k+5)-F(1,8*k+6)
    assert t==F(p(k+1),q(k+1)), k
x=F(0); ds=[]
for n in range(1,41):
    x=(16*x+F(p(n),q(n)))%1
    ds.append(int(16*x))
hexpi="243F6A8885A308D313198A2E03707344A4093822299F31D008"
got=''.join('%X'%d for d in ds)
print("BC digits floor(16 x_n):", got)
print("pi hex frac          :", hexpi[:40])
# 2. de Bruijn graph: A^n = J for words of length n over b letters
def dbA(b,n):
    V=list(itertools.product(range(b),repeat=n)); idx={v:i for i,v in enumerate(V)}
    A=[[0]*len(V) for _ in V]
    for v in V:
        for a in range(b): A[idx[v]][idx[v[1:]+(a,)]]+=1
    return A
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
for b,n in [(2,2),(2,3),(3,2)]:
    A=dbA(b,n); P=A
    for _ in range(n-1): P=mm(P,A)
    print("dB",b,n,"A^n all ones:", all(x==1 for r in P for x in r))
# 3. BEST count of de Bruijn sequences (b!)^(b^(k-1))/b^k vs brute force for b=2,k=3,4; b=3,k=2
def count_db(b,k):
    L=b**k; c=0
    for s in itertools.product(range(b),repeat=L):
        if s[0]!=0: continue
        w=s+s[:k-1]; blocks={w[i:i+k] for i in range(L)}
        if len(blocks)==L: c+=1
    # each cyclic sequence counted once per rotation starting with 0... count rotations properly
    return c
def cyc_count(b,k):
    L=b**k; seen=set()
    for s in itertools.product(range(b),repeat=L):
        w=s+s[:k-1]
        if len({w[i:i+k] for i in range(L)})==L:
            seen.add(min(s[i:]+s[:i] for i in range(L)))
    return len(seen)
for b,k in [(2,3),(2,4),(3,2)]:
    print("BEST",b,k, math.factorial(b)**(b**(k-1))//b**k, "brute", cyc_count(b,k))
# 4. Lloyd ratio 2 ln2 / pi^2
print("Lloyd ops/bit/crossing at both floors:", 2*math.log(2)/math.pi**2)
# 5. coherent vs incoherent: mean |sum e^{i th}|^2 over phases in m-th roots, N actors
import cmath
for N,m in [(3,3),(4,2),(3,4)]:
    tot=0
    for th in itertools.product(range(m),repeat=N):
        s=sum(cmath.exp(2j*math.pi*t/m) for t in th); tot+=abs(s)**2
    print("N",N,"m",m,"mean |sum|^2 =",round(tot/m**N,9),"coherent",N*N)
# 6. sound crossing vs subdivision
for l in (3,20): print("width",l,"m sound crossing ms",round(1000*l/343,1))
print("sixteenth at 120 bpm ms",60000/120/4)
# 7. plasma: photon mass hbar*omega_p/c^2 at n=1e18 m^-3
e=1.602176634e-19; me=9.1093837e-31; eps0=8.8541878128e-12; hbar=1.054571817e-34; c=299792458
n=1e18; wp=math.sqrt(n*e*e/(eps0*me)); print("omega_p",wp,"m_eff/m_e",hbar*wp/c**2/me)
