"""Enumerate exterior pencils of a signed label multiset, before choosing internal blocks."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve().parent


def profiles(target,patterns,low,high):
    # First exhaust the smallest occupied label, with the blocks through it sorted.
    rem=list(target)
    choices=[[] for _ in target]
    for i,b in enumerate(patterns):
        q=tuple(Counter(b).items())
        if not q:continue
        for x,_ in q:choices[x].append((i,q))
    selected=[]
    def dfs(start,minimum):
        x=next((i for i in range(start,len(rem)) if rem[i]),len(rem))
        if x==len(rem):
            if low<=len(selected)<=high:yield tuple(sorted(selected))
            return
        if x!=start:minimum=0
        if len(selected)>=high:return
        for j,q in choices[x]:
            if j<minimum or any(rem[t]<k for t,k in q):continue
            for t,k in q:rem[t]-=k
            selected.append(j)
            yield from dfs(x,j)
            selected.pop()
            for t,k in q:rem[t]+=k
    return dfs(0,0)


def point_options(n,blocks,x):
    rem=n.copy();rem[x]-=1
    shortened=[]
    for b in blocks:
        c=list(b)
        if x in c:c.remove(x)
        else:c=[]
        shortened.append(c)
    return list(profiles(rem,shortened,13,13))


def pattern_system(o):
    from flint import fmpq_mat
    ns=o['multiplicities']
    blocks=o['patterns']
    pairs=list(combinations_with_replacement([i for i,n in enumerate(ns) if n],2))
    def feature(v):
        return [comb(v[i],2) if i==j else v[i]*v[j] for i,j in pairs]+[v[i] for i in range(26)]
    cols=[feature(Counter(b)) for b in blocks]
    rhs=feature(ns)
    rhs[-26:]=[13*n for n in ns]
    mat=fmpq_mat(cols).transpose()
    labels=o['point_labels']
    actual=Counter(tuple(sorted(labels[x] for x in b)) for b in o['example_blocks'])
    y=[actual[tuple(b)] for b in blocks]
    assert mat*fmpq_mat(len(y),1,y)==fmpq_mat(len(rhs),1,rhs)
    return mat.rank(),y


if __name__=='__main__':
    cases=json.loads((HERE/'Inputs/support30.json').read_text())['instances']
    for j in map(int,sys.argv[1:]):
        o=cases[j];rank,y=pattern_system(o)
        n=o['multiplicities'];bs=o['patterns']
        counts={x:len(point_options(n,bs,x)) for x,m in enumerate(n) if m}
        print(j,'type rank',rank,'of',len(bs),'point profiles',counts,flush=True)
        hist=Counter(len(t) for t in profiles(n,bs,8,13))
        print('exterior profiles',j,sorted(hist.items()),sum(hist.values()),flush=True)
