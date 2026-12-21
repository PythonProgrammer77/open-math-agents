"""Full disjoint-pair projection without assuming any automorphism of a putative extension."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json,sys
from Exterior30 import partitions,geometry
from TypePencils30 import HERE


def stabilizer(o,B):
    labels=list(map(tuple,json.loads((HERE/'Inputs/support30.json').read_text())['labels']))
    ids={v:i for i,v in enumerate(labels)}
    tag=o['point_labels'];ns=o['multiplicities']
    patterns=[tuple(sorted(tag[x] for x in b)) for b in B]
    point_sig=[tuple(sorted(patterns[j] for j,b in enumerate(B) if x in b)) for x in range(30)]
    keys={(tag[i],point_sig[i]):i for i in range(30)}
    assert len(keys)==30
    bindex={tuple(sorted(b)):i for i,b in enumerate(B)}
    group=[]
    for a,b,c in product(labels,repeat=3):
        image=[tuple((i*u+j*v+k*w)%3 for u,v,w in zip(a,b,c)) for i,j,k in labels]
        if (0,0,0) in image:continue
        p=[ids[z] for z in image]
        if any(ns[i]!=ns[j] for i,j in enumerate(p)):continue
        tmap={t:tuple(sorted(p[x] for x in t)) for t in set(patterns)}
        pp=[keys.get((p[x],tuple(sorted(tmap[t] for t in s)))) for x,s in zip(tag,point_sig)]
        if None in pp:continue
        bg=[bindex.get(tuple(sorted(pp[x] for x in b))) for b in B]
        if None not in bg:
            assert len(set(bg))==127
            group.append(bg)
    return group


def orbits(items,G):
    items=set(items);ids={};reps=[]
    while items:
        p=min(items)
        orbit={tuple(sorted(g[i] for i in p)) for g in G}
        assert orbit<=items
        for t in orbit:ids[t]=len(reps)
        reps.append((p,len(orbit)))
        items-=orbit
    return reps,ids


def model(o,B):
    b,pairs=geometry(B)
    G=stabilizer(o,B)
    P,ids=orbits(pairs,G)
    parts=sorted(partitions(b))
    Q,qids=orbits(parts,G)
    cols=[Counter(ids[k] for k in combinations(q,2)) for q,m in Q]
    rhs=[n for p,n in P]
    return cols,rhs,Q,G,parts


if __name__=='__main__':
    from ExteriorMoments import sparse
    from scipy.optimize import linprog,milp,LinearConstraint,Bounds
    import numpy as np
    source,index,out=Path(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3])
    line=list(map(int,source.read_text().splitlines()[index].split()))
    B=[[x for x in range(30) if n>>x&1] for n in line[5:]]
    o=json.loads((HERE/'Inputs/support30.json').read_text())['instances'][2]
    cols,rhs,Q,G,_=model(o,B)
    A=sparse(cols,len(rhs))
    hi=np.array([m for q,m in Q])
    print('group',len(G),'pair orbits',len(rhs),'partition orbits',len(cols),flush=True)
    dual=linprog(np.zeros(len(rhs)),A_ub=-A.T,b_ub=np.zeros(len(cols)),A_eq=[rhs],b_eq=[-1],bounds=(None,None))
    print('separator search',dual.message,flush=True)
    if dual.success:
        from fractions import Fraction
        from math import lcm
        for n in (50,500,10000,1000000):
            w=[Fraction(float(v)).limit_denominator(n) for v in dual.x];s=lcm(*(a.denominator for a in w));w=[int(a*s) for a in w]
            if sum(a*v for a,v in zip(w,rhs))<0 and all(sum(w[k]*a for k,a in c.items())>=0 for c in cols):
                out.write_text(json.dumps(dict(dual=w)));print('exact separation verified');break
    else:
        res=milp(np.zeros(len(cols)),integrality=np.ones(len(cols)),bounds=Bounds(0,hi),constraints=LinearConstraint(A,rhs,rhs),options={'time_limit':60})
        print('integer system',res.message,flush=True)
        if res.x is not None:
            x=[round(k) for k in res.x];got=[0]*len(rhs)
            for c,t in zip(cols,x):
                for k,a in c.items():got[k]+=a*t
            assert got==rhs and all(0<=k<=m for k,m in zip(x,hi))
            out.write_text(json.dumps(dict(orbit_counts=x)))
