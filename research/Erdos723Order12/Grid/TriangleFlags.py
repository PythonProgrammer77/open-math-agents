"""Reciprocal near-transversal descriptions and rectangle counts in actual field planes."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Enumerators'))
from PositiveControls import plane,FIELDS
def audit(q):
    n=q-1;lines=plane(q);ray={};S={};near={};dirs=range(1,q)
    for l in lines:
        if (l>>(q*q)).bit_count()!=1:continue
        s=(l>>(q*q)).bit_length()-1
        if s not in dirs:continue
        cells={(x,y) for x,y in product(dirs,repeat=2) if l>>(q*x+y)&1}
        if l&1:
            assert len(cells)==n
            for z in cells:assert z not in ray;ray[z]=s
        else:
            a=next(x for x in dirs if l>>(q*x)&1);b=next(y for y in dirs if l>>y&1)
            assert (a,b) not in S
            S[a,b]=s;near[a,b]=cells
    grid=set(product(dirs,repeat=2))
    for R in (ray,S):
        assert set(R)==grid
        assert all({R[x,y] for x in dirs}==set(dirs) for y in dirs)
        assert all({R[x,y] for y in dirs}==set(dirs) for x in dirs)
    def missing(T,marks,d,opposite):
        for (a,b),c in marks.items():
            cells=T[a,b];assert len(cells)==n-1
            assert {x for x,y in cells}==set(dirs)-{a} and {y for x,y in cells}==set(dirs)-{b}
            assert {opposite[x,y] for x,y in cells}==set(dirs)-{c}
    missing(near,S,dirs,ray)
    inv={x:{p for p,t in near.items() if x in t} for x in grid};missing(inv,ray,dirs,S)
    for p,t in near.items():
        for z,u in near.items():
            if p<z:assert len(t&u)==int(p[0]!=z[0] and p[1]!=z[1] and S[p]!=S[z])
    equal=sum(ray[z]==S[z] for z in grid)
    assert equal==(n*n if q%2==0 else 0)
    return equal
if __name__=='__main__':
    for q in FIELDS:print(q,audit(q))
