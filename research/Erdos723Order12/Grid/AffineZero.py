"""Quotient the sign systems of the first support-30 profile before expanding offsets."""
from FiberAffine import Model,evaluate,reduce_rows
from TypePencils30 import HERE
from pathlib import Path
from itertools import product
from collections import Counter
import json,sys

def mask(v):return sum((x%2)<<i for i,x in enumerate(v))
def bits(x,n):return [(x>>i)&1 for i in range(n)]
def sign(x):return -1 if x else 1

def stabilizer(o):
    labels=list(map(tuple,json.loads((HERE/'Inputs/support30.json').read_text())['labels']))
    ids={x:i for i,x in enumerate(labels)}
    ns=o['multiplicities']
    for a,b,c in product(labels,repeat=3):
        image=[tuple((i*u+j*v+k*w)%3 for u,v,w in zip(a,b,c)) for i,j,k in labels]
        if (0,0,0) in image:continue
        p=[ids[x] for x in image]
        if all(ns[i]==ns[j] for i,j in enumerate(p)):yield p

def linear_type(rows,order):
    image={tuple(row[i] for i in order) for row in rows}
    d={(r[0],r[1]):r[2:] for r in image}
    assert len(d)==9 and all(x in (1,2) for k in ((0,1),(1,0)) for x in d[k])
    return mask([v==2 for j in range(len(d[1,0])) for v in (d[1,0][j],d[0,1][j])])

def tables(A,perms):
    by={tuple(g):b for kind,j,g,k,b in A.spec}
    result=[]
    for p in perms:
        tab=[]
        for kind,j,g,k,b in A.spec:
            assert kind=='latin'
            dest=[p[x] for x in g];order=sorted(range(len(g)),key=dest.__getitem__)
            outbits=by[tuple(sorted(dest))];w=2*(len(g)-2);pat=[]
            for h in range(1<<w):
                s=bits(h,w)
                if len(g)==4 and h.bit_count()%2==0:
                    pat.append(0);continue
                rows=[(u,v)+tuple((sign(s[2*i])*u+sign(s[2*i+1])*v)%3 for i in range(len(g)-2)) for u,v in product(range(3),repeat=2)]
                pat.append(linear_type(rows,order)<<outbits)
            tab.append((b,(1<<w)-1,pat))
        result.append(tab)
    return result

def sign_orbits(A,o):
    gs=list(stabilizer(o))
    gauge=[]
    for x in A.groups:
        v=[0]*A.bits
        for kind,j,g,k,b in A.spec:
            for i,z in enumerate(g[2:]):
                for m in (0,1):v[b+2*i+m]=int(x in (g[m],z))
        gauge.append(v)
    echelon=[(i,mask(v)) for i,v in sorted(reduce_rows(gauge,2).items())]
    def normal(s):
        for i,v in echelon:
            if s>>i&1:s^=v
        return s
    S=[0]
    for row in A.free:
        v=mask(row);S+= [h^v for h in S]
    states={s for s in S if all(((s>>k)&15).bit_count()%2 for k in A.quad)}
    assert len(states)==32768
    actions=tables(A,gs)
    reps=[];todo=set(states)
    for s in sorted(states):
        if s not in todo:continue
        orbit={normal(sum(t[(s>>b)&m] for b,m,t in a)) for a in actions}
        assert orbit<=todo and len(gs)%len(orbit)==0
        todo-=orbit;reps.append((s,len(orbit)))
    print('label stabilizer',len(gs),'admissible sign systems',len(states),'sign orbits',len(reps),'sizes',dict(sorted(Counter(h for _,h in reps).items())),flush=True)
    return reps

def main(dest):
    o=json.loads((HERE/'Inputs/support30.json').read_text())['instances'][0];A=Model(o)
    reps=sign_orbits(A,o);total=0;reduced=0;hist=Counter()
    with dest.open('w') as f:
        for s,h in reps:
            sv=bits(s,A.bits);K,forms=A.offsets(sv)
            assert not forms
            n=(3**len(K)+1)//2
            total+=h*n;hist[len(K)]+=h;reduced+=n
            for coords in product(range(3),repeat=len(K)):
                if next((z for z in coords if z),0)==2:continue
                shifts=evaluate(K,coords,3)
                print(0,s,h,len(K),sum(v*3**i for i,v in enumerate(coords)),*A.materialize(sv,shifts),file=f)
    print('fiber orbits',total,'offset dimensions by sign multiplicity',dict(sorted(hist.items())),'before remaining sign stabilizers',reduced,flush=True)
if __name__=='__main__':main(Path(sys.argv[1]))
