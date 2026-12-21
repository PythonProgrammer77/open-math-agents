"""Exact-cover search for an internally realizable signed pencil with cubic negative graph."""
from itertools import combinations
from collections import defaultdict
from pathlib import Path
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
from BalancedSkeleton import confirm
import json,sys

def graphs():
    c={tuple(sorted((i,(i+1)%12))) for i in range(12)}
    yield 'cycle and opposite chords',sorted(c|{(i,i+6) for i in range(6)})
    yield 'three tetrahedra',sorted((a,b) for a,b in combinations(range(12),2) if a//4==b//4)
    yield 'two K3,3',sorted((a,b) for a,b in combinations(range(12),2) if a//6==b//6 and a//3!=b//3)
    for shift in (1,2):
        es={(i,6+i) for i in range(6)}
        for i in range(6):es|={tuple(sorted([i,(i+1)%6])),tuple(sorted([6+i,6+(i+shift)%6]))}
        yield 'Petersen-type '+str(shift),sorted(es)

def trial(graph,budget):
    groups=defaultdict(list);entries=[]
    for T in list(map(tuple,graph))+[(i,) for i in range(12)]:
        for B in combinations([x for x in range(12) if x not in T],len(T)+1):
            entries.append((B,T));j=len(entries)
            keys=[('block',T)]+[('pair',p) for p in combinations(B,2)]+[('through',(i,p)) for i in T for p in B]
            for k in keys:groups[k].append(j)
    pool=IDPool(start_from=len(entries)+1)
    with Solver(name='cadical195') as s:
        for v in groups.values():s.append_formula(CardEnc.equals(v,1,vpool=pool,encoding=EncType.seqcounter))
        s.conf_budget(budget)
        ok=s.solve_limited()
        if ok is not True:return str(ok),None
        true=set(k for k in s.get_model() if 0<k<=len(entries))
        selected=[entries[k-1] for k in sorted(true)]
        answer=dict(blocks=[b for b,t in selected],classes=[[j for j,(b,t) in enumerate(selected) if i in t] for i in range(12)])
        confirm(answer);return 'verified',answer
if __name__=='__main__':
    d=Path(sys.argv[1])
    for name,g in graphs():
        status,o=trial(g,int(sys.argv[2]));print(name,status,flush=True)
        if o:
            (d/'balanced-skeleton.json').write_text(json.dumps(o,separators=(',',':'))+'\n');break
