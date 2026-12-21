"""Reconstruct any forced additions to the final 31-point internal support."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from Exterior30 import geometry,partitions
from FortyCompletion import subplanes,ternary_rank
import sys,json

def run(d):
    b=[int(a) for a in (d/'second-residual31.txt').read_text().splitlines()[12].split()[2:]]
    blocks,pairs=geometry([[i for i in range(31) if m>>i&1] for m in b],31)
    rows=sorted(partitions(blocks,31));alive=(d/'final31.alive').read_bytes()
    assert len(alive)==len(rows)
    pairsets={j:set(combinations(r,2)) for j,(r,v) in enumerate(zip(rows,alive)) if v}
    candidates={p:set() for p in pairs}
    for i,z in pairsets.items():
        for p in z:candidates[p].add(i)
    chosen=[];remaining=set(pairs);active=set(pairsets)
    print('usable pencils',len(active),'initial degree-one pairs',sum(len(x)==1 for x in candidates.values()),flush=True)
    while remaining:
        p=min(remaining,key=lambda p:(len(candidates[p]&active),p));opt=candidates[p]&active
        if len(opt)!=1:
            assert opt
            break
        i=opt.pop();chosen.append(i);remaining-=pairsets[i]
        for e in pairsets[i]:active-=candidates[e]
    print('forced',len(chosen),'sizes',dict(Counter(len(rows[i]) for i in chosen)),'uncovered',len(remaining),flush=True)
    assert len(chosen)==9
    ext=list(map(set,[rows[i] for i in chosen]))
    B=[frozenset(s|{31+i for i,q in enumerate(ext) if z in q}) for z,s in enumerate(blocks)]
    print('augmented block sizes',dict(Counter(map(len,B))),flush=True)
    adj=[{j for j,p in enumerate(ext) if i!=j and v.isdisjoint(p)} for i,v in enumerate(ext)]
    # A size-twelve pencil has exactly one line disjoint from the support.
    cliques={tuple(sorted({i}|a)) for i,a in enumerate(adj) if len(ext[i])==12}
    assert all(len(q)==4 and all(v in adj[u] for u,v in combinations(q,2)) for q in cliques)
    B += [frozenset(31+i for i in q) for q in sorted(cliques)]
    assert len(B)==130 and all(len(z)==4 for z in B)
    assert Counter(p for b in B for p in combinations(sorted(b),2))==Counter(combinations(range(40),2))
    planes=subplanes(B)
    through=[sum(b<=set(p) for p in planes) for b in B]
    print('extra secants',sorted(cliques),'subplanes',len(planes),'through each line',dict(Counter(through)),flush=True)
    assert len(planes)==40 and set(through)=={4}
    (d/'forty-31.json').write_text(json.dumps(dict(chosen=chosen,blocks=[sorted(s) for s in B],subplanes=sorted(planes),line_multiplicities=through),separators=(',',':'))+'\n')
if __name__=='__main__':run(Path(sys.argv[1]))
