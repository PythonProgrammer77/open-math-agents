"""Positive triples when a normalized nonzero word is supported on four general axes."""
from collections import Counter
from itertools import combinations,permutations


def main():
    pts=[(i,j) for i in range(4) for j in range(4) if i!=j]
    pairs={frozenset((p,q)) for p,q in combinations(pts,2) if p[0]!=q[0] and p!=q[::-1]}
    assert len(pairs)==48
    triples=[frozenset(c) for c in combinations(pts,3) if all(frozenset(p) in pairs for p in combinations(c,2))]
    edges={t:{frozenset(p) for p in combinations(t,2)} for t in triples}
    through={p:[t for t in triples if p<=t] for p in pairs}
    def dfs(left,selected):
        if not left:
            yield frozenset(selected)
            return
        options=min(([t for t in through[p] if edges[t]<=left] for p in left),key=len)
        for t in options:yield from dfs(left-edges[t],selected+[t])
    designs=set(dfs(pairs,[]))
    def act(d,p):
        return frozenset(frozenset((p[x],p[y]) for x,y in t) for t in d)
    group=list(permutations(range(4)))
    # Burnside counts orbits of the two signed systems with the axes renamed together.
    fixed=[sum(act(d,p)==d for d in designs) for p in group]
    squared=[sum(act(act(d,p),p)==d for d in designs) for p in group]
    assert sum(fixed)%24==0 and sum(x*x for x in fixed)%24==0
    pairs_signed=sum(x*x for x in fixed)//24
    pairs_unsigned=(sum(x*x for x in fixed)+sum(squared))//48
    print('triple tables',len(designs),'single axis-orbits',sum(fixed)//24,
          'pairs with signs named',pairs_signed,'pairs up to sign',pairs_unsigned)
    print('fixed counts',sorted(Counter(fixed).items()))


if __name__=='__main__':main()
