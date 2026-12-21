"""Exact character table of one twelve-point ternary pencil block, modulo constants."""
from collections import Counter
from itertools import combinations_with_replacement,product
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json,sys
TYPES=[s for s in combinations_with_replacement(range(13),3) if sum(s)==12 and len({a%3 for a in s})==1]
COST=[12-max(s) for s in TYPES]
def character_table():
    labels={s:j for j,s in enumerate(TYPES)}
    reps=[]
    for a,b,c in TYPES:
        reps.append((0,)*a+(1,)*b+(2,)*c)
    table=[[0]*9 for _ in range(9)]
    for v in product(range(3),repeat=10):
        x=(0,)+v+(-sum(v)%3,)
        c=Counter(x)
        j=labels[tuple(sorted(c[i] for i in range(3)))]
        for k,y in enumerate(reps):
            # Twice the real part of the character is 2 or -1.
            table[j][k]+=2 if sum(a*b for a,b in zip(x,y))%3==0 else -1
    assert all(v%2==0 for r in table for v in r)
    table=[[v//2 for v in r] for r in table]
    assert all(sum(table[i][j]*table[j][k] for j in range(9))==59049*(i==k)
               for i,k in product(range(9),repeat=2))
    return table

def subspace_bound(table,r):
    from scipy.optimize import linprog
    from flint import fmpq_mat
    n=3**r
    res=linprog([-v for v in COST],A_ub=[[-x for x in row] for row in table[1:]],
            b_ub=[0]*8,A_eq=[[1]+[0]*8,[1]*9],b_eq=[1,n],bounds=(0,None),method='highs')
    assert res.success
    eq=[[1]+[0]*8+[1],[1]*9+[n]];active=[]
    for i,v in enumerate(res.x):
        if v<1e-7:eq.append([int(j==i) for j in range(9)]+[0])
    for row in table[1:]:
        if abs(sum(a*b for a,b in zip(row,res.x)))<1e-6:eq.append(row+[0])
    m,rk=fmpq_mat(eq).rref();assert rk==9
    w=[Q(str(m[i,9])) for i in range(9)]
    assert w[0]==1 and sum(w)==n and min(w)>=0 and min(sum(a*b for a,b in zip(w,row)) for row in table)>=0
    # Recover an exact dual certificate for the numerical candidates.
    mar=res.ineqlin.marginals
    act=[i for i,v in enumerate(mar) if v<-1e-7]
    zeros=[i for i,v in enumerate(res.lower.marginals) if v>1e-7]
    mat=[]
    for i in range(9):
        mat.append([int(i==0),1]+[-table[j+1][i] for j in act]+[-int(k==i) for k in zeros]+[COST[i]])
    E,rr=fmpq_mat(mat).rref();count=len(mat[0])-1
    par=[Q(0)]*count
    for j in range(rr):
        vals=[Q(str(E[j,k])) for k in range(count+1)]
        h=next(k for k,v in enumerate(vals) if v);assert h<count;par[h]=vals[-1]
    assert min(par[2:],default=0)>=0
    assert all(sum(x*y for x,y in zip(a[:-1],par))==a[-1] for a in mat)
    maximum=par[0]+n*par[1]
    assert maximum==sum(a*b for a,b in zip(COST,w))
    return maximum/(n-1),[str(v) for v in par],act,zeros
if __name__=='__main__':
    p=Path(sys.argv[1]);t=character_table();out={}
    for r in range(1,11):
        avg,*cert=subspace_bound(t,r);print(r,avg,'six supports',6*avg,flush=True);out[r]=[str(avg),cert]
    p.write_text(json.dumps(dict(types=TYPES,character_table=t,local_bound=out),separators=(',',':'))+'\n')
