"""Verify common-coordinate triangle charts on the Hall planes of orders 9 and 16."""
from itertools import combinations,product
from collections import Counter
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Enumerators'))
from PositiveControls import field

def hall(q):
    r=isqrt(q);add,mul=field(q)
    def power(x,n):
        v=1
        for _ in range(n):v=mul[v][x]
        return v
    sub=[x for x in range(q) if power(x,r)==x]
    assert len(sub)==r
    directions=[{(u,mul[m][u]) for u in range(q)} for m in range(q) if m not in sub]
    rays={tuple(sorted(mul[t][x] for x in sub)) for t in range(1,q)}
    directions.extend(set(product(ray,repeat=2)) for ray in sorted(rays))
    assert len(directions)==q+1
    assert Counter(z for d in directions for z in d if z!=(0,0))==Counter(z for z in product(range(q),repeat=2) if z!=(0,0))
    lines=[];cells=set(product(range(q),repeat=2))
    for k,D in enumerate(directions):
        remaining=cells.copy()
        while remaining:
            a,b=min(remaining);coset={(add[a][x],add[b][y]) for x,y in D}
            assert len(coset)==q and coset<=remaining
            remaining-=coset
            lines.append(frozenset({q*x+y for x,y in coset}|{q*q+k}))
    lines.append(frozenset(range(q*q,q*q+q+1)))
    return lines

class Plane:
    def __init__(self,q,lines):
        n=q*q+q+1
        self.q=q;self.lines=lines;self.join={};self.meet={}
        assert len(lines)==n and all(len(l)==q+1 for l in lines)
        for i,l in enumerate(lines):
            for a,b in combinations(sorted(l),2):
                assert (a,b) not in self.join;self.join[a,b]=self.join[b,a]=i
        assert len(self.join)==n*(n-1)
        for i,j in combinations(range(n),2):
            v=lines[i]&lines[j];assert len(v)==1
            self.meet[i,j]=self.meet[j,i]=next(iter(v))
    def chart(self,ell,o,d,e):
        L=self.lines;join=self.join;meet=self.meet
        A=sorted(L[join[o,d]]-{o,d});B=sorted(L[join[o,e]]-{o,e})
        R={};S={};inner={}
        for a,b in product(A,B):
            p=meet[join[a,e],join[b,d]];inner[a,b]=p
            R[a,b]=meet[join[o,p],ell];S[a,b]=meet[join[a,b],ell]
        colors=L[ell]-{d,e}
        for T in (R,S):
            assert all({T[a,b] for b in B}==colors for a in A)
            assert all({T[a,b] for a in A}==colors for b in B)
        for (a,b),s in S.items():
            l=L[join[a,b]];hits=[v for v,p in inner.items() if p in l]
            assert {v[0] for v in hits}==set(A)-{a} and {v[1] for v in hits}==set(B)-{b}
            assert {R[v] for v in hits}==colors-{s}
        return sum(R[p]!=S[p] for p in R)
if __name__=='__main__':
    for q in (9,16):
        plane=Plane(q,hall(q))
        for ell in (len(plane.lines)-1,0,q*(q-isqrt(q))):
            line=sorted(plane.lines[ell]);o=next(p for p in range(q*q+q+1) if p not in line)
            pairs=list(combinations(line,2))
            tested=pairs[::max(1,len(pairs)//16)]
            hist=Counter(plane.chart(ell,o,d,e) for d,e in tested)
            print('Hall order',q,'line',ell,'origin',o,'mismatch counts',dict(sorted(hist.items())),flush=True)
