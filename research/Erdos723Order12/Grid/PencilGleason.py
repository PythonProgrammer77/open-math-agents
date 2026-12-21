"""Exact ordinary self-dual enumerator for the 156-point punctured pencil under H."""
from math import comb,ceil,floor
from fractions import Fraction
from pathlib import Path
import argparse,json


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):c[i+j]+=x*y
    return c


def power(a,n):
    out=[1]
    for _ in range(n):out=mul(out,a)
    return out


def product(*args):
    z=[1]
    for a,n in args:z=mul(z,power(a,n))
    return z


def data():
    zero=[1]+[0]*11+[2];root=[0,0,1]+[0]*8+[2];triple=[0,0,0,1]+[0]*5+[1,0,0,1]
    counts=[(1,[(zero,13)]),(144*143,[(zero,1),(root,12)]),
            (2*156*comb(12,3),[(zero,1),(triple,12)]),
            (2*(comb(144,3)-156*comb(12,3)),[(root,3),(triple,10)])]
    sparse=[0]*157
    for k,shape in counts:
        coeff=product(*shape)
        for j,x in enumerate(coeff):sparse[j]+=k*x
    A=[1,0,0,8];B=[0,0,0,1,0,0,-3,0,0,3,0,0,-1]
    basis=[product((A,39-3*j),(B,j))+[0]*(157-len(product((A,39-3*j),(B,j)))) for j in range(14)]
    base=[0]*157
    for j in range(13):
        c=sparse[3*j]-base[3*j];assert basis[j][3*j]==1
        base=[v+c*x for v,x in zip(base,basis[j])]
    v=basis[13];offset=base[39];base=[y-offset*w for y,w in zip(base,v)]
    assert all(base[j]==sparse[j] for j in range(39)) and base[39]==0 and v[39]==1
    lo=max((Fraction(s-y,w),j) for j,(s,y,w) in enumerate(zip(sparse,base,v)) if w>0)
    hi=min((Fraction(s-y,w),j) for j,(s,y,w) in enumerate(zip(sparse,base,v)) if w<0)
    assert all(y>=s for y,s,w in zip(base,sparse,v) if w==0)
    return sparse,base,v,lo,hi


def mac_k(i,j):
    return sum((-1)**r*2**(j-r)*comb(i,r)*comb(156-i,j-r)
               for r in range(max(0,j-156+i),min(j,i)+1))


def rank_mod(p=1009):
    pivots={}
    for j in range(157):
        row=[(mac_k(i,j)-3**78*(i==j))%p for i in range(0,157,3)]
        for k in sorted(pivots):
            q=row[k]
            if q:row=[(x-q*y)%p for x,y in zip(row,pivots[k])]
        k=next((i for i,z in enumerate(row) if z),None)
        if k is not None:
            z=pow(row[k],-1,p);pivots[k]=[(v*z)%p for v in row]
    return len(pivots)


def macwilliams(w):
    for j in range(157):
        num=0
        for i,x in enumerate(w):
            if x:
                K=mac_k(i,j)
                num+=x*K
        assert num==3**78*w[j]


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--save',type=Path);args=parser.parse_args()
    sparse,base,v,lo,hi=data();r=rank_mod();assert r==39
    for j in range(14):
        col=product(([1,0,0,8],39-3*j),([0,0,0,1,0,0,-3,0,0,3,0,0,-1],j));macwilliams(col+[0]*(157-len(col)))
    print('rank modulo 1009 and independent invariant columns:',r,14)
    print('sparse ordinary coefficients',[(i,n) for i,n in enumerate(sparse[:40]) if n]);print('admissible A39 endpoints and binding weights',lo,hi)
    low=2*ceil(max(Fraction(61178),lo[0])/2);high=2*floor(hi[0]/2)
    if low<=high:
        witness=[x+low*y for x,y in zip(base,v)];assert all(x>=s and (i==0 or x%2==0) for i,(x,s) in enumerate(zip(witness,sparse)))
        macwilliams(witness);print('verified formal spectrum at',low,'upper even endpoint',high)
        if args.save:args.save.write_text(json.dumps({'length':156,'dimension':78,'A39':low,'coefficients':witness},separators=(',',':'))+'\n')
