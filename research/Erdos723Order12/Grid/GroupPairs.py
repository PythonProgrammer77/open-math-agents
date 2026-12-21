"""All abelian simultaneously developed pairs on twelve points, up to explicit isotopies."""
from FiveSquares import add,transversals,residual
from itertools import permutations,product,combinations
from collections import Counter
from pathlib import Path
from math import gcd,lcm
from fractions import Fraction as Q
import json
import sys
N=12
identity=tuple(range(N))
Z=(0,)*N
I=[6*(i//6)+(-i)%6 for i in identity]
diff=lambda a,b:add(a,I[b])
def automorphisms():
    # The three involutions and the two generators of the characteristic order-three factor.
    invol=[3,6,9];out=[]
    for a,b in permutations(invol,2):
        for c in (2,4):
            m={0:0,6:a,3:b,9:add(a,b),2:c,4:add(c,c)}
            p=tuple(add(m[6*(i//6)+3*(i%2)],m[(i%6-3*(i%2))%6]) for i in identity)
            assert len(set(p))==N and all(p[add(x,y)]==add(p[x],p[y]) for x,y in product(identity,repeat=2))
            out.append(p)
    assert len(set(out))==12
    return out
def transform(f):
    A=automorphisms()
    for a,b,c in permutations((Z,identity,f)):
        h=[0]*N
        for x in identity:h[diff(b[x],a[x])]=diff(c[x],a[x])
        for t in identity:
            g=[diff(h[add(x,t)],h[t]) for x in identity]
            for p in A:
                v=[0]*N
                for x in identity:v[p[x]]=p[g[x]]
                yield tuple(v)
def orbits():
    T,_=transversals([identity],True)
    S={tuple(add(x,c) for x,c in enumerate(h)) for h in T}
    assert len(S)==16512
    rows=[]
    while S:
        f=min(S);O=set(transform(f));assert O<=S
        S-=O;rows.append((f,len(O)))
    return rows
def certificate(cols):
    from scipy.optimize import linprog
    import numpy as np
    n=1+max(max(a) for a in cols)
    A=np.array([[int(k in row) for k in range(n)] for row in cols],dtype=float)
    L=len(cols)
    t=linprog(np.ones(2*L),A_ub=np.hstack((-A.T,A.T)),b_ub=[0]*n,A_eq=[[1]*L+[-1]*L],b_eq=[-1])
    if not t.success:
        r=linprog([0]*n,A_eq=A,b_eq=[1]*L)
        if r.success:
            for k in (100,1000,10000,1000000):
                v=[Q(float(x)).limit_denominator(k) for x in r.x]
                if all(sum(v[a] for a in row)==1 for row in cols):return {'counts':list(map(str,v))}
        return {'open':True}
    for D in (1000,10000,1000000):
        y=[Q(float(a-b)).limit_denominator(D) for a,b in zip(t.x,t.x[L:])]
        den=lcm(*(v.denominator for v in y));w=[int(v*den) for v in y]
        if sum(w)<0 and all(sum(v for v,row in zip(w,cols) if k in row)>=0 for k in range(n)):
            return {'dual':[[i,w[i]] for i in range(L) if w[i]]}
    raise ValueError('rational certificate not recovered')
def verify(rows,cases):
    results=Counter()
    for (f,n),case in zip(rows,cases,strict=True):
        assert list(f)==case['f'] and n==case['orbit']
        T,P,E=residual([identity,f],True)
        if E:assert E[0]==tuple(case['hole']);result='uncovered pair'
        else:
            cs=sorted(set(map(tuple,P)))
            if 'dual' in case:
                w=case['dual'];assert sum(x for i,x in w)<0
                assert all(sum(y for i,y in w if k in cs[i])>=0 for k in range(len(T)))
                result='inconsistent averaged coverage'
            elif 'counts' in case:
                a=list(map(Q,case['counts']))
                assert min(a)>=0 and len(a)==len(T) and all(sum(a[k] for k in c)==1 for c in cs)
                result='fractionally feasible'
            else:result='unresolved'
        results[result]+=n
    print(dict(results))
if __name__=='__main__':
    rows=orbits();p=Path(__file__).with_name('abelian-pair-tests.json')
    print('normalized orthomorphisms',sum(n for _,n in rows),'explicit isotopy orbits',len(rows),flush=True)
    if '--discover' in sys.argv:
        cases=[]
        for f,n in rows:
            T,C,E=residual([identity,f],True)
            answer={'hole':E[0]} if E else certificate(sorted(set(map(tuple,C))))
            cases.append(dict(f=f,orbit=n,transversals=len(T),**answer))
        p.write_text(json.dumps(cases,separators=(',',':'))+'\n')
    verify(rows,json.loads(p.read_text()))
