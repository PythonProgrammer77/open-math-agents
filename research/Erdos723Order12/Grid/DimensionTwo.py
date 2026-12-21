"""Exhaust the dimension-two vertex-zero boundary, including simultaneous direction pencils."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import json
from PrivateTrace import AXES,SYMBOLS,PAIRS,opposite,projections,allowable,verified
from Boundary import boundary,pencils
from GridExtension import resolutions


def candidates():
    return [r for r in product(SYMBOLS,repeat=4) if allowable(r)]


def exact_covers():
    rows=candidates()
    pairs=[(i,j,x,y) for i,j in PAIRS for x,y in product(SYMBOLS,repeat=2) if opposite(x)!=y]
    ids={p:k for k,p in enumerate(pairs)}
    covers=[]
    options=[0]*len(ids)
    for j,r in enumerate(rows):
        items=tuple(ids[p] for p in projections(r))
        covers.append(sum(1<<a for a in items))
        for a in items:options[a] |= 1<<j
    conflicts=[]
    for r in rows:
        bad=0
        for p in projections(r):bad |= options[ids[p]]
        conflicts.append(bad)
    # The two all-zero traces are forced. Fix the equal triple for nonzero label 1.
    chosen=tuple(rows.index(r) for r in ((0,0,0,0),(9,9,9,9),(1,1,1,0)))
    left=(1<<len(pairs))-1
    viable=(1<<len(rows))-1
    for j in chosen:left ^= covers[j];viable &= ~conflicts[j]
    nodes=[0]
    def dfs(left,viable,path):
        nodes[0]+=1
        if not left:
            yield [rows[j] for j in path]
            return
        sel=None; size=len(rows)+1
        b=left
        while b:
            bit=b & -b;b^=bit
            opts=options[bit.bit_length()-1]&viable
            n=opts.bit_count()
            if not n:return
            if n<size:sel=opts;size=n
        while sel:
            bit=sel & -sel;sel^=bit;j=bit.bit_length()-1
            yield from dfs(left^covers[j],viable&~conflicts[j],path+(j,))
    return nodes,dfs(left,viable,chosen)


def test(rows):
    verified(rows)
    matching={(i,j):[opposite(x) for x in SYMBOLS] for i,j in PAIRS}
    cells,traces=boundary(sorted(rows),matching)
    directions=list(pencils(cells,traces))
    assignments=list(resolutions(directions,len(traces)))
    # The (2,2) interior cell uses the row and column each numbered zero.
    local=list(pencils(cells,traces,(2,2)))
    good=[]
    for ass in assignments:
        color={j:d for d,c in enumerate(ass) for j in directions[c]}
        if any(len({color[j] for j in p})==11 for p in local):
            good.append(ass)
    return len(directions),len(assignments),len(local),len(good)


if __name__=='__main__':
    nodes,solutions=exact_covers()
    outcomes=Counter()
    for sol in solutions:
        v=test(sol);outcomes[v]+=1
        if v[-1]:
            print('survivor',v,flush=True)
    print('search nodes',nodes[0],'boundaries',sum(outcomes.values()),'outcomes',sorted(outcomes.items()))
