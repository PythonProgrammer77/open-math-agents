"""Test individual Boolean layers against all facets of the discrete cubic moment cone."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from VerifyRankSquare import spectra
from SquareCuts import weight_floor
from SquareFlags import populations
from collections import Counter
import sys

def transform(A,q,k):
    n=len(A)-1
    rows=[[1]*(n+1)]
    if n:rows.append([(q-1)*n-q*i for i in range(n+1)])
    for j in range(1,n):
        v=[((q-1)*n-q*i-(q-2)*j)*u-(q-1)*(n+1-j)*w for i,(u,w) in enumerate(zip(rows[-1],rows[-2]))]
        assert all(y%(j+1)==0 for y in v)
        rows.append([y//(j+1) for y in v])
    out=[sum(x*y for x,y in zip(row,A)) for row in rows]
    assert all(t%(q**k)==0 for t in out)
    return [t//(q**k) for t in out]

def bounds(j,r,H):
    n=157
    def ok(t):
        if not H:return True
        return (weight_floor(t,'kernel' if r==79 else 'row')<=j and
                weight_floor(r-j+t,'row' if r==79 else 'kernel')<=n-j)
    return [t for t in range(max(0,j-r),min(j,n-r)+1) if ok(t)]

def facets(xs):
    if len(xs)<=3:
        # Interpolating polynomials give the individual mass bounds.
        from itertools import combinations
        for sign in [-1,1]:
            yield sign,xs
        for t in xs:
            poly=[x for x in xs if x!=t]
            sign=(-1)**sum(x>t for x in poly)
            yield sign,poly
        return
    for i in range(1,len(xs)-1):yield 1,[xs[0],xs[i],xs[i+1]]
    for i in range(len(xs)-2):yield -1,[xs[i],xs[i+1],xs[-1]]

def coefficients(sign,roots):
    p=[sign]
    for r in roots:
        a=[0]*(len(p)+1)
        for j,v in enumerate(p):a[j]-=r*v;a[j+1]+=v
        p=a
    return p+[0]*(4-len(p))

def levels(file,H):
    S=spectra(file)
    D=[S[0]]+[transform(A,3**g,78) for g,A in enumerate(S) if g]
    for side,A in enumerate((S,D)):
        for j in range(158):
            u=[sum(comb(157-v,j-v)*a for v,a in enumerate(row[:j+1])) for row in A]
            ts=bounds(j,79-side,H);xs=[3**t for t in ts]
            for sign,roots in facets(xs):
                p=coefficients(sign,roots)
                val=sum(a*b for a,b in zip(p,u))
                if val<0:yield side,j,p,val,roots

if __name__=='__main__':
    for name in ('Overlap/joint-family/genus-three-all-positive-integer.json','Grid/revised-genus-three.json'):
        for H in (False,True):
            cases=list(levels(name,H));print(name,'H floors',H,'violations',len(cases),'layers',sorted(set((s,j) for s,j,*_ in cases))[:24])
            if cases:print('First',cases[0])
