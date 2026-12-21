"""Homogeneous three-point complete-enumerator perturbations with zero two-point projections."""
from collections import Counter
from functools import cache
from itertools import combinations,product
from math import prod
from pathlib import Path
from fractions import Fraction
import argparse,json
from PairDesign import kraw

N=154;Q=3**79
states=list(product(range(3),repeat=4))

def key(s):
    t,*x=s;return min((t,x.count(1),x.count(2)),((-t)%3,x.count(2),x.count(1)))
representatives={key(x):x for x in states}

def harmonic(v,j):
    even=(-2,1,1);odd=(0,1,-1)
    return sum(prod((odd if i in A else even)[t] for i,t in enumerate(v)) for A in combinations(range(3),j))

VARS=[(s,w,j) for s in (0,1) for w in range(40,158) if w%3==s for j in range(4) if s or j%2==0]
TARGET=VARS.index((1,40,0))

def entry(v,s,j):
    t=v[0]
    if (t!=0)!=(s!=0):return 0
    return (-1 if t==2 and j%2 else 1)*harmonic(v[1:],j)

@cache
def transform(r,s,j):
    coeff=[0]*4
    for t in states:
        phase=(-r[0]*t[0]+sum(i*k for i,k in zip(r[1:],t[1:])))%3
        coeff[sum(z!=0 for z in t[1:])]+=(2 if not phase else -1)*entry(t,s,j)
    assert all(x%2==0 for x in coeff)
    return [x//2 for x in coeff]

@cache
def K(k,j):return kraw(N,k,j) if 0<=k<=N else 0


def matrix(p=0):
    for r in representatives.values():
        h=sum(z!=0 for z in r[1:]);direct={(s,j):entry(r,s,j) for s,w,j in VARS};fourier={(s,j):transform(r,s,j) for s,w,j in VARS}
        for i in range(N+1):
            row=[]
            for s,w,j in VARS:
                coeff=fourier[s,j]
                v=sum(a*K(w-b,i) for b,a in enumerate(coeff) if a)
                if w==i+h:v-=Q*direct[s,j]
                row.append(v%p if p else v)
            yield row
        for wt in range(N+1,158):
            if wt-h>N:
                row=[int(wt==w)*direct[s,j] for s,w,j in VARS]
                if any(row):yield [x%p for x in row] if p else row


def derive(out):
    from flint import nmod_mat,fmpq_mat
    from math import lcm,gcd
    p=1009;rows=list(matrix(p));targets=[[int(v==(1,40,j)) for v in VARS] for j in range(4)]
    M=nmod_mat(rows,p);rank=M.rank();full=nmod_mat(rows+targets,p).rank();assert rank==234 and full==len(VARS)==238
    tr,r=M.transpose().rref();assert r==rank
    inds=[next(k for k in range(tr.ncols()) if tr[i,k]) for i in range(r)];take=set(inds)
    exact=[row for i,row in enumerate(matrix()) if i in take]+targets
    rhs=[[int(i==rank+j) for j in range(4)] for i in range(len(exact))];vectors=fmpq_mat(exact).solve(fmpq_mat(rhs));result=[]
    for j in range(4):
        v=[Fraction(str(vectors[i,j])) for i in range(len(VARS))]
        den=lcm(*(x.denominator for x in v));z=[int(x*den) for x in v];g=gcd(*z);z=[x//g for x in z]
        result.append([[*t,str(v)] for t,v in zip(VARS,z) if v])
    out.write_text(json.dumps({'prime':p,'independent_rows':inds,'basis':result},separators=(',',':'))+'\n');verify(out)


def verify(out):
    d=json.loads(out.read_text());indices=[];values=[]
    for j,vec in enumerate(d['basis']):
        v={tuple(g[:3]):int(g[3]) for g in vec};v40=[v.get((1,40,t),0) for t in range(4)]
        assert v40[j] and sum(bool(a) for a in v40)==1
        values.append(v40[j]);indices.append(sorted((VARS.index(k),a) for k,a in v.items()))
    n=0;rankrows=set(d['independent_rows']);mod=[]
    for i,row in enumerate(matrix()):
        assert all(sum(row[k]*a for k,a in items)==0 for items in indices);n+=1
        if i in rankrows:mod.append([z%d['prime'] for z in row])
    # Small modular Gaussian elimination, independent of the exact basis solver.
    p=d['prime'];assert p==1009;pv={}
    for row in mod:
        for k in sorted(pv):
            if u:=row[k]:row=[(x-u*y)%p for x,y in zip(row,pv[k])]
        k=next(i for i,x in enumerate(row) if x);a=pow(row[k],-1,p);pv[k]=[(z*a)%p for z in row]
    assert len(pv)==len(VARS)-len(indices)==234
    print('verified',n,'equations on all four independent integer directions; rank 234 of 238')
    print('independent signed degree-three coefficients at weight 40:',values,'unsigned triple change',8*values[0])


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--derive',action='store_true');a=p.parse_args();out=Path(__file__).with_name('triple-harmonic.json')
    if a.derive:derive(out)
    else:verify(out)
