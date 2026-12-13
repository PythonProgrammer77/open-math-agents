"""Direct exhaustive search over required red edges, without SAT or vertex-cover variables."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse,json
from cap_orbits import E
from donor_check import cardinality


@lru_cache(None)
def richest(a,b,k):
    allowed=[m for m in range(1<<(a*b)) if cardinality(a,b,m)<=k]
    allowed.sort(key=lambda m:(m.bit_count(),m),reverse=True)
    return [next((m for m in allowed if (m&z)==z),-1) for z in range(1<<(a*b))]


def decide(s,c):
    profiles=[richest(s[i],s[j],k) for (i,j),k in zip(E,c)]
    v=[(i,k) for i in range(4) for k in range(s[i])]
    incident=[[(E.index((i,j)),1<<(a*s[j]+b)) for (i,a),(j,b) in combinations(five,2) if i!=j] for five in combinations(v,5)]
    history=set();count=0
    def force(req):
        nonlocal count
        if req in history:return False
        count+=1;chosen=[a[x] for a,x in zip(profiles,req)];assert min(chosen)>=0
        moves=None
        for options in incident:
            if any(chosen[e]&b for e,b in options):continue
            valid=[(e,b|req[e]) for e,b in options if profiles[e][b|req[e]]>=0]
            if moves is None or len(valid)<len(moves):moves=valid
            if not valid:break
        if moves is None:return True
        for e,b in moves:
            if force(req[:e]+(b,)+req[e+1:]):return True
        history.add(req);return False
    return force((0,)*6),count


def main():
    p=argparse.ArgumentParser();p.add_argument('results',type=Path);a=p.parse_args()
    total=0;cases=0
    for r in json.loads(a.results.read_text()):
        feasible,nodes=decide(tuple(r['s']),tuple(r['cap']));assert feasible==(r['status']=='SAT')
        print(r['s'],r['cap'],r['status'],'states',nodes,flush=True);total+=nodes;cases+=1
    print('all',cases,'cases independently decided by branching on',total,'required-red states')

if __name__=='__main__':main()
