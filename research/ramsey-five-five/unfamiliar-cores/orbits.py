from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

def automorphisms(graph):
    n=len(graph); permutations=[]
    def refine(c,d):
        while True:
            def signatures(colors):
                return [(colors[i],tuple(sorted(colors[j] for j in graph[i]))) for i in range(n)]
            lc,ld=signatures(c),signatures(d); types={key:i for i,key in enumerate(sorted(set(lc+ld)))}
            x=[types[t] for t in lc]; y=[types[t] for t in ld]
            if Counter(x)!=Counter(y):return
            if len(set(x))==len(set(c)):return x,y
            c,d=x,y
    def recurse(c,d):
        refined=refine(c,d)
        if not refined:return
        c,d=refined
        counts=Counter(c)
        if len(counts)==n:
            d_inv={col:i for i,col in enumerate(d)}; p=tuple(d_inv[x] for x in c)
            assert all({p[j] for j in graph[i]}==graph[p[i]] for i in range(n));permutations.append(p);return
        candidates=[t for t in counts if counts[t]>1]; chosen=min(candidates,key=lambda t:counts[t]); i=c.index(chosen)
        x=c.copy();fresh=max(c)+1;x[i]=fresh
        for j,col in enumerate(d):
            if col==chosen:
                y=d.copy();y[j]=fresh;recurse(x,y)
    recurse([0]*n,[0]*n)
    assert len(permutations)==len(set(permutations))
    return permutations

a=Path(sys.argv[1]); rows=[line for line in a.read_text().splitlines() if not line.startswith('#')];graph=[{j for j,c in enumerate(row) if c=='1'} for row in rows]
perms=automorphisms(graph);print(a,len(perms),flush=True)
for k in map(int,sys.argv[2:]):
    seen=set();reps=[];base=range(len(rows))
    for s in combinations(base,k):
        m=sum(1<<i for i in s)
        if m in seen:continue
        orbit={sum(1<<p[i] for i in s) for p in perms};seen.update(orbit);reps.append(m)
    from math import comb
    assert len(seen)==comb(len(rows),k)
    Path(f'{a.stem}-reps{k}.txt').write_text(''.join(f'{m:x}\n' for m in reps));print(a,k,len(reps),flush=True)
