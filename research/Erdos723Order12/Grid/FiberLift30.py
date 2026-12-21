"""Lift fixed point pencils to internal block systems for inputs with fibers of size at most three."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product,permutations
from functools import reduce
from math import gcd,comb
from TypePencils30 import HERE,pattern_system
from ExteriorMoments import position_data
from Exterior30 import geometry
import json,sys


def all_populations(o):
    from flint import fmpz_mat
    rank,y=pattern_system(o)
    if rank==len(y):return [y]
    assert rank==len(y)-1
    cols=[]
    for b in o['patterns']:
        v=Counter(b)
        cols.append([comb(v[i],2) if i==j else v[i]*v[j] for i,j in combinations_with_replacement(range(26),2)]
                    +[v[i] for i in range(26)])
    M,d=fmpz_mat(cols).transpose().nullspace()
    assert d==1
    v=[int(M[j,0]) for j in range(len(y))];k=reduce(gcd,v);v=[t//k for t in v]
    lo=max(-(a//b) for a,b in zip(y,v) if b>0)
    hi=min(a//-b for a,b in zip(y,v) if b<0)
    return [[a+t*b for a,b in zip(y,v)] for t in range(lo,hi+1)]


PAIR={p:i for i,p in enumerate(combinations(range(30),2))}


def option(blocks):
    mask=0;out=[]
    for b in blocks:
        q=sum(1<<PAIR[p] for p in combinations(sorted(b),2))
        if q&mask:return None
        mask |= q;out.append(sum(1<<x for x in b))
    return mask,tuple(sorted(out))


def family(b,m,groups,degree):
    if not m:return [(0,())]
    choices=[tuple(sorted(sum(t,()))) for t in product(*(combinations(groups[x],k) for x,k in Counter(b).items()))]
    choices=[c for c in choices if all(degree[i] for i in c)]
    if m==len(choices):arr=[choices]
    elif m==9:
        assert len(set(b))==len(b) and all(len(groups[x])==3 for x in b)
        latin=[z for z in product(permutations(range(3)),repeat=3) if all(len(set(c))==3 for c in zip(*z))]
        arr=([tuple(groups[x][i] for x,i in zip(b,(a,c)+tuple(l[a][c] for l in squares)))
              for a,c in product(range(3),repeat=2)] for squares in product(latin,repeat=len(b)-2))
    else:arr=combinations(choices,m)
    answer=[]
    for blocks in arr:
        if Counter(i for row in blocks for i in row)!=degree:continue
        t=option(blocks)
        if t is not None:answer.append(t)
    return list(dict.fromkeys(answer))


def choices(o,y):
    n=o['multiplicities'];bs=o['patterns'];ps=position_data(o,y)
    if ps is None:return
    ids=list(ps)
    groups={x:list(range(sum(n[:x]),sum(n[:x])+n[x])) for x in ids}
    for selection in product(*(ps[x][1] for x in ids)):
        deg=[Counter() for _ in bs]
        for x,chosen in zip(ids,selection):
            for pt,idx in zip(groups[x],chosen):
                for k in ps[x][0][idx]:deg[k][pt]+=1
        yield [family(b,m,groups,d) for b,m,d in zip(bs,y,deg)]


def decompose(cols):
    if any(not c for c in cols):return
    def dfs(tables,used,sets):
        while tables:
            good=[[v for v in col if not v[0]&used] for col in tables]
            i=min(range(len(good)),key=lambda j:len(good[j]))
            opts=good.pop(i)
            if not opts:return
            if len(opts)>1:
                for m,s in opts:yield from dfs(good,used|m,sets+s)
                return
            mask,s=opts[0];used|=mask;sets+=s;tables=good
        assert used.bit_count()==435 and len(sets)==127
        yield tuple(sorted(sets))
    yield from dfs(cols,0,())


if __name__=='__main__':
    idx=int(sys.argv[1])
    o=json.loads((HERE/'Inputs/support30.json').read_text())['instances'][idx]
    solutions=set()
    for z,y in enumerate(all_populations(o)):
        for j,cols in enumerate(choices(o,y)):
            if '--count-options' in sys.argv:
                print(z,j,dict(Counter(map(len,cols))),flush=True)
            else:
                sols=set(decompose(cols));solutions.update(sols)
                print('population',z,'signatures',j,'realizations',len(sols),flush=True)
    if '--count-options' not in sys.argv:
        print('distinct',len(solutions),flush=True)
        if len(sys.argv)>2:
            with open(sys.argv[2],'w') as target:
                for j,ss in enumerate(sorted(solutions)):
                    print(idx,0,0,j,1,*ss,file=target)
