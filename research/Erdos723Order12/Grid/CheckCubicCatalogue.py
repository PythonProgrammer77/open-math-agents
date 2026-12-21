"""Certify completeness of the 12-vertex cubic catalog by independent labeled mass."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial,prod,comb
from pathlib import Path


def read_graph(line):
    raw=[ord(c)-63 for c in line.strip()];assert raw[0]==12
    nb=[0]*12;j=0
    for v in range(1,12):
        for u in range(v):
            if raw[1+j//6]>>(5-j%6)&1:nb[u]|=1<<v;nb[v]|=1<<u
            j+=1
    assert j==66 and all(n.bit_count()==3 for n in nb)
    return tuple(nb)


def invariants(g):
    inv=[]
    for u,adj in enumerate(g):
        reach=1<<u;shells=[]
        while True:
            new=reach
            for v,n in enumerate(g):
                if reach>>v&1:new|=n
            if new==reach:break
            shells.append((new^reach).bit_count());reach=new
        inners=tuple(sorted((g[v]&adj).bit_count() for v in range(12) if adj>>v&1))
        inv.append((tuple(shells),inners))
    return inv


def isomorphisms(a,b,ia,ib):
    if sorted(ia)!=sorted(ib):return 0
    domains=[sum(1<<j for j in range(12) if v==ib[j]) for v in ia]
    def rec(remaining,choices):
        if not remaining:return 1
        i=min(remaining,key=lambda i:choices[i].bit_count());targets=choices[i];others=remaining-{i}
        count=0
        while targets:
            e=targets&-targets;targets^=e;q=e.bit_length()-1
            nex=choices.copy()
            for j in others:
                nex[j]&=(b[q] if a[i]>>j&1 else ~(b[q]|e))
                if not nex[j]:break
            else:count+=rec(others,nex)
        return count
    return rec(set(range(12)),domains)


@cache
def count_degree_sequence(deg):
    if not deg:return 1
    d,*rest=deg
    if d==0:return 1
    if d>len(rest) or sum(deg)%2:return 0
    # Choosing distinct neighbors among labeled vertices reduces the residual degrees.
    ans=0;degrees=Counter(rest);keys=sorted(k for k in degrees if k)
    def rec(i,left,counts,ways):
        nonlocal ans
        if i==len(keys):
            if left:return
            nxt=list(rest)
            for k,j in counts:
                # Process ascending k, so a previously decremented k cannot reappear as a higher one.
                for _ in range(j):nxt[nxt.index(k)]=k-1
            ans+=ways*count_degree_sequence(tuple(sorted(nxt,reverse=True)));return
        k=keys[i]
        for j in range(min(left,degrees[k])+1):rec(i+1,left-j,counts+[(k,j)],ways*comb(degrees[k],j))
    rec(0,d,[],1);return ans


if __name__=='__main__':
    path=Path(__file__).with_name('cubic12.g6');gs=[read_graph(l) for l in path.read_text().splitlines()];ins=list(map(invariants,gs));mass=0
    for i,g in enumerate(gs):
        for j in range(i):assert isomorphisms(g,gs[j],ins[i],ins[j])==0
        aut=isomorphisms(g,g,ins[i],ins[i]);v,r=divmod(factorial(12),aut);assert r==0;mass+=v
    independent=count_degree_sequence((3,)*12)
    assert mass==independent
    print(len(gs),'nonisomorphic graphs; independent labeled mass',mass)
