"""Exact private-cell row multisets for each pointed triangle-free common link."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from clique_blocks import graph6

@lru_cache(None)
def projections(directory,c,l,r):
    result=defaultdict(set)
    for w in (Path(directory)/f'r35_{c}.g6').read_text().splitlines():
        g=graph6(w);e=sum(map(len,g))//2
        for u,nei in enumerate(g):
            if len(nei)!=l+1:continue
            for v in nei:
                if len(g[v])!=r+1:continue
                a=nei-{v};b=g[v]-{u};p=sorted(set(range(c))-a-b-{u,v});internal=sum(y in g[x] for i,x in enumerate(p) for y in p[:i]);
                for aa in permutations(a):
                    for bb in permutations(b):
                        block=sum(1<<(i*r+j) for i,x in enumerate(aa) for j,y in enumerate(bb) if y in g[x]);z=aa+bb
                        trace=tuple(sorted(sum(1<<i for i,x in enumerate(z) if x in g[y]) for y in p))
                        result[block].add((e,internal,trace))
    return result

if __name__=='__main__':
    from collections import Counter
    for c,a,b in [(9,0,3),(10,0,3),(13,3,3),(10,0,0)]:
        data=projections('../ramsey-degree-ledger',c,a,b)
        for m in list(data)[:1]:print(c,a,b,m,len(data[m]),Counter(x[0] for x in data[m]));print([q for q in sorted(data[m]) if q[0]==max(z[0] for z in data[m])][:8])
