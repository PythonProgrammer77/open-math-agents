"""Independent trial divisions on extremal rows, no library primality or factoring."""
from math import isqrt
from fractions import Fraction
from collections import namedtuple
import sys
def primes_under(N):
    table=bytearray([1])*(N+1)
    table[0:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if table[p]:table[p*p:N+1:p]=bytes((N-p*p)//p+1)
    return [i for i in range(2,N+1) if table[i]]
def factors(x):
    assert 0<x<=limit**2
    for p in primes:
        if p*p>x:break
        while x%p==0:
            yield p
            x//=p
    if x>1:yield x
def phi(x):
    y=x
    for p in set(factors(x)):y-=y//p
    return y
extremes={34420,34862,34889,35537,36186,36760,38192,38236,42286,42410,46052,46565,48707,57800,60900,107545}
with open(sys.argv[1] if len(sys.argv)>1 else 'cases.out') as f:
    Row=namedtuple('Row',next(f).split())
    cases=[]
    for line in f:
        n,label,*rest=line.split()
        row=Row(int(n),label,*map(int,rest))
        if row.T400>row.b or row.n in extremes:
            cases.append(row)
limit=max(c.n for c in cases)
primes=primes_under(limit)
def certify(c):
    n=c.n
    verified=[]
    for k in range(1,isqrt(n-1)+1):
        m=n-k*k
        v=phi(k*k)*phi(m)-1
        fs=list(factors(v))
        assert fs and v>1
        verified.append((k,m,v,fs))
    assert c.M==len(verified) and c.b==c.M//(c.n.bit_length()-1)
    S=sum(v<2*fs[0]**2 for k,m,v,fs in verified)
    A=sum(len(fs)==1 for k,m,v,fs in verified)
    cube=sum(v<fs[0]**3 for k,m,v,fs in verified)
    pairs=sorted((Fraction(fs[1],fs[0]),k,fs[0],fs[1]) for k,m,v,fs in verified if len(fs)==2)
    T=sum(r<2 for r,k,p,q in pairs)
    assert sum(q==p+2 for r,k,p,q in pairs)==c.twin
    assert not any(p==q for r,k,p,q in pairs) and c.sq==0
    assert T-len({p*q for r,k,p,q in pairs if r<2})==c.dupT
    assert A-len({v for k,m,v,fs in verified if len(fs)==1})==c.dupP
    assert (A,S,T,cube-A)==(c.A,c.S,c.T,c.Tcube)
    for j in (101,105,110,125,150,300,400,800,1600):
        assert sum(r<Fraction(j,100) for r,k,p,q in pairs)==getattr(c,'T'+str(j))
    inside=[fs for k,m,v,fs in verified if k>=2 and m>=3 and v<fs[0]**3]
    IP=sum(len(fs)==1 for fs in inside)
    IT=len(inside)-IP
    print(f"n={n} A={A} S={S} T={T} b={c.b} CubeS={cube} CubeT={cube-A} InteriorCubeS={len(inside)} InteriorCubeT={IT}")
    if n in extremes:
        print("  (k,p,q) q<3p:",' '.join(str((k,p,q)) for r,k,p,q in pairs if r<3))
    if c.T400>c.b:
        sub=[t for t in pairs if t[1]>=2 and n-t[1]**2>=3]
        return [(a[c.b][0],n,a[:c.b+1]) if len(a)>c.b else None for a in (pairs,sub)]
table=[certify(c) for c in cases]
print("independent rows",len(cases))
for i,label in enumerate(('All','Interior')):
    alpha,n,cert=min(t[i] for t in table if t and t[i])
    assert alpha<4
    print(f"{label} critical ratio = {alpha} ({float(alpha)}) at {n}")
    for r,k,p,q in cert:print(f"  k={k:3d}  p={p:5d}  q={q:5d}  ratio={r}  F={p*q}")
