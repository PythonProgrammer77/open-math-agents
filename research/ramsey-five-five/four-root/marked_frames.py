"""Orbit counts for two-link starts of the disjoint/adjacent structural split.
Every automorphism preserves the complete adjacency and nonadjacency matrix.
"""
from collections import Counter
from functools import cache
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import sys
from link_roles import graph6

def automorphisms(g):
    n=len(g);deg=[r.bit_count() for r in g]
    invariant=[(deg[i],tuple(sorted(deg[j] for j in range(n) if g[i]>>j&1))) for i in range(n)]
    classes={z:[j for j in range(n) if invariant[j]==z] for z in set(invariant)}
    order=sorted(range(n),key=lambda i:(len(classes[invariant[i]]),-deg[i]))
    image=[-1]*n
    def extend(k,used):
        if k==n:
            yield tuple(image);return
        i=order[k]
        for j in classes[invariant[i]]:
            if used>>j&1:continue
            if any((g[i]>>x&1)!=(g[j]>>image[x]&1) for x in order[:k]):continue
            image[i]=j
            yield from extend(k+1,used|(1<<j))
    return list(extend(0,0))

def inv(p):return tuple(p.index(i) for i in range(len(p)))
def comp(a,b):return tuple(a[i] for i in b)
@cache
def weights(A,B,swap,mark):
    s=len(A[0]);vertices=range(s) if mark else [-1]
    states={(p,v) for p in permutations(range(s)) for v in vertices};num=0
    while states:
        p,v=next(iter(states))
        orb={(comp(b,comp(p,inv(a))),a[v] if mark else -1) for a in A for b in B}
        if swap:orb|={(inv(q),q[u] if mark else -1) for q,u in tuple(orb)}
        assert (p,v) in orb
        states.difference_update(orb);num+=1
    return num

def run(source,dest):
    marked_edges=Counter();groups=Counter();vertices=Counter()
    with dest.open("w") as out:
        print("order catalog aut_count vertex_orbits edge_orbits",file=out)
        for n in range(10,14):
            for index,s in enumerate((source/f"r35_{n}.g6").read_text().splitlines(),1):
                g=graph6(s);aut=automorphisms(g)
                assert aut and all(len(set(p))==n for p in aut)
                remaining=set(combinations(range(n),2));remaining={e for e in remaining if g[e[0]]>>e[1]&1}
                E=V=0
                while remaining:
                    u,v=next(iter(remaining))
                    orb={tuple(sorted((p[u],p[v]))) for p in aut}
                    assert orb<=remaining;remaining-=orb;E+=1
                todo=set(range(n))
                while todo:
                    v=min(todo);orbit={p[v] for p in aut};assert orbit<=todo;todo-=orbit
                    neigh=[j for j in range(n) if g[v]>>j&1];s=len(neigh)
                    G=tuple(sorted({tuple(neigh.index(p[j]) for j in neigh) for p in aut if p[v]==v}))
                    assert 1<=s<=4
                    groups[s,G]+=1;vertices[n,s]+=1;V+=1
                marked_edges[n]+=E
                print(n,index,len(aut),V,E,file=out)
    print("edge-marked types",sorted(marked_edges.items()))
    count=sum(marked_edges.values());small=marked_edges[10]+marked_edges[11]
    print("opposite marked frames with maximum codegree at least 12",comb(count+1,2)-comb(small+1,2))
    print("vertex-marked types by order, tip degree",sorted(vertices.items()))
    for mark in (False,True):
        totals=Counter()
        items=list(groups.items())
        for i,((s,A),a) in enumerate(items):
            totals[s]+=a*weights(A,A,True,mark)+comb(a,2)*weights(A,A,False,mark)
            for (ss,B),b in items[:i]:
                if ss==s:totals[s]+=a*b*weights(A,B,False,mark)
        print("adjacent marked frames; fourth root selected",mark,sorted(totals.items()),"total",sum(totals.values()))
if __name__=="__main__":run(Path(sys.argv[1]),Path(sys.argv[2]))
