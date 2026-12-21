"""Coordinatize the four-axis traces and enumerate all partitions seen from a grid cell."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from PrivateTrace import cyclic, opposite, verified


def boundary(rows, matching):
    def place(i,x):
        if i==0:return 0,x+2
        if i==1:return 1,matching[0,1].index(x)+2
        if i==2:return x+2,0
        return matching[2,3].index(x)+2,1
    traces=[[(0,0),(1,1)],[(0,1),(1,0)]]
    for row in range(2):
        for col in range(2):
            i=1-row
            j=3-col
            for x,y in enumerate(matching[i,j]):
                traces.append([(row,col),place(i,x),place(j,y)])
    traces += [[place(i,x) for i,x in enumerate(t)] for t in rows]
    traces=[tuple(sorted(t)) for t in traces]
    assert len(set(traces))==132
    assert all(len(set(a for a,b in t))==len(t)==len(set(b for a,b in t)) for t in traces)
    actual=Counter(tuple(sorted(p)) for t in traces for p in combinations(t,2))
    cells=[(a,b) for a in range(12) for b in range(12) if min(a,b)<2]
    expected={p for p in combinations(cells,2) if p[0][0]!=p[1][0] and p[0][1]!=p[1][1]}
    assert actual==Counter(expected)
    return cells,traces


def pencils(cells,traces,location=None):
    """At infinity cover 44 boundary cells. At (r,c) remove its row and column."""
    cells=[p for p in cells if location is None or (p[0]!=location[0] and p[1]!=location[1])]
    idmap={p:k for k,p in enumerate(cells)}
    cols=[0]*len(cells)
    rows={}
    for j,t in enumerate(traces):
        if all(p in idmap for p in t):
            mask=sum(1<<idmap[p] for p in t)
            rows[j]=mask
            for p in t:cols[idmap[p]] |= 1<<j
    conflict={j:0 for j in rows}
    for j in rows:
        for p in traces[j]:conflict[j] |= cols[idmap[p]]
    def dfs(left,avail,chosen):
        if not left:
            assert len(chosen)==(12 if location is None else 11)
            yield tuple(sorted(chosen))
            return
        bits=left
        best=None
        while bits:
            v=bits & -bits;bits^=v
            opts=cols[v.bit_length()-1]&avail
            if not opts:return
            if best is None or opts.bit_count()<best.bit_count():best=opts
        while best:
            v=best & -best;best^=v
            j=v.bit_length()-1
            yield from dfs(left^rows[j],avail&~conflict[j],chosen+(j,))
    return dfs((1<<len(cells))-1,sum(1<<j for j in rows),())


def model(name):
    if name=='signed':
        rows=json.loads((Path(__file__).resolve().parent/'private-dimension-two.json').read_text())
        verified(rows)
        matching={(i,j):[opposite(x) for x in range(10)] for i,j in combinations(range(4),2)}
    elif name=='cyclic':
        rows=cyclic()
        matching={(i,j):[(x+(5 if i else 0))%10 for x in range(10)] for i,j in combinations(range(4),2)}
    else:raise ValueError(name)
    return boundary(rows,matching)


if __name__=='__main__':
    import sys
    cells,traces=model(sys.argv[1])
    loc=None if len(sys.argv)<4 else tuple(map(int,sys.argv[2:4]))
    solutions=list(pencils(cells,traces,loc))
    counts=Counter(j for s in solutions for j in s)
    print(sys.argv[1],loc,'pencils',len(solutions),'covered traces',len(counts),'degree range',min(counts.values(),default=0),max(counts.values(),default=0))
    if len(sys.argv)>4:
        Path(sys.argv[4]).write_text(json.dumps(solutions,separators=(',',':')))
