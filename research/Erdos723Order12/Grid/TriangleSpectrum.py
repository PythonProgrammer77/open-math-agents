"""Exact ordinary MacWilliams feasibility for the kernel shortened off a triangle."""
from fractions import Fraction as Q
from math import comb,gcd,lcm
from functools import reduce,lru_cache
from pathlib import Path
import json,sys

def transform(n):
    values=[[1]*(n+1)]
    for j in range(n):
        row=[]
        for w in range(n+1):
            top=(2*n-3*w-j)*values[j][w]
            if j:top-=2*(n-j+1)*values[j-1][w]
            assert top%(j+1)==0
            row.append(top//(j+1))
        values.append(row)
    return values

def lp(d,n=121,k=45,low=17):
    from flint import fmpq_mat
    K=transform(n);ws=list(range(42,n+1,3))
    size=3**k
    B={j:0 for j in range(low+1)}
    B.update({0:1,10:242,11:66})
    eq=[[K[j][w] for w in ws]+[size*b-K[j][0]] for j,b in B.items()]
    M,r=fmpq_mat(eq).rref()
    rows=[[Q(str(M[i,j])) for j in range(len(ws)+1)] for i in range(r)]
    piv=[next(j for j,v in enumerate(row) if v) for row in rows]
    free=[j for j in range(len(ws)) if j not in piv]
    assert len(ws) not in piv
    A=[[Q(0) for j in range(len(free)+1)] for w in ws]
    for j,p in enumerate(free):A[p][j+1]=1
    for p,row in zip(piv,rows):A[p]=[row[-1]]+[-row[j] for j in free]
    dual=[]
    for j in range(n+1):
        out=[sum(K[j][w]*a[i] for w,a in zip(ws,A)) for i in range(1+len(free))]
        out[0]+=K[j][0];dual.append([v/size for v in out])
    rows=A+dual[low+1:]
    def integer(r):
        den=lcm(*(a.denominator for a in r));v=[int(a*den) for a in r];g=reduce(gcd,v,0) or 1
        return [i//g for i in v]
    rows=list(map(integer,rows))
    def terms(r):
        return ' '.join(f'{"+" if a>0 else "-"} {abs(a)} x{i}' for i,a in enumerate(r) if a)
    nfree=len(free)
    with (d/'triangle-spectrum.lp').open('w') as f:
        print('Minimize\n target: x0\nSubject To',file=f)
        for j,r in enumerate(rows):print(f' c{j}: {terms(r[1:])} >= {-r[0]}',file=f)
        print('Bounds\n'+'\n'.join(f' x{i} free' for i in range(nfree))+'\nEnd',file=f)
    print(len(eq),'fixed dual weights',len(ws),'kernel weights',nfree,'free parameters',len(rows),'inequalities',flush=True)
    return ws,free,A,dual,rows

def verify(d):
    ws,fs,A,B,rows=lp(d)
    data=(d/'triangle-spectrum.sol').read_text()
    if 'INFEASIBLE' in data.upper():return
    vs=[Q(0) for j in fs]
    for l in data.splitlines():
        t=l.split()
        if t and t[0].startswith('x') and t[0][1:].isdigit():vs[int(t[0][1:])]=Q(t[-1])
    ev=lambda row:sum(v*x for v,x in zip(row,[1]+vs))
    assert min(map(ev,rows))>=0
    a=[Q(0)]*122;a[0]=1
    for w,r in zip(ws,A):a[w]=ev(r)
    b=list(map(ev,B))
    assert sum(a)==3**45 and min(b)>=0
    print('verified rational enumerators; integer?',all(v.denominator==1 for v in a+b),flush=True)
    (d/'triangle-rational.json').write_text(json.dumps({'A':list(map(str,a)),'B':list(map(str,b))},separators=(',',':'))+'\n')
if __name__=='__main__':
    d=Path(sys.argv[1])
    if '--verify' in sys.argv:verify(d)
    else:lp(d)
