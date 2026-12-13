"""Classify even the nonmaximal capacity profiles using the 28 verified maximal cases."""
from collections import defaultdict
from itertools import permutations,product
from pathlib import Path
import argparse,json
from cap_orbits import E,label_demands
from direct_graph_search import decide


def main():
    p=argparse.ArgumentParser();p.add_argument('results',type=Path);a=p.parse_args()
    negative=defaultdict(set)
    for r in json.loads(a.results.read_text()):
        if r['status']!='UNSAT':continue
        s=tuple(r['s']);c=tuple(r['cap'])
        for perm in permutations(range(4)):
            if tuple(s[x] for x in perm)==s:
                negative[s].add(tuple(c[E.index(tuple(sorted((perm[i],perm[j]))))] for i,j in E))
    total=0;covered=0;inherited=0;noncover=[]
    for s,demands in sorted(label_demands().items()):
        options=[range(max(0,s[i]+s[j]-4),min(s[i],s[j])+1) for i,j in E]
        for c in product(*options):
            total+=1
            if any(all(v<=w for v,w in zip(req,c)) for req in demands):covered+=1;continue
            if any(all(v<=w for v,w in zip(c,d)) for d in negative[s]):inherited+=1;continue
            feasible,nodes=decide(s,c)
            print('remaining',s,c,'feasible',feasible,'states',nodes)
            if feasible:noncover.append((s,c))
    sub=decide((2,2,3,3),(0,1,1,1,1,2));assert not sub[0]
    assert total-covered==598 and len(noncover)==2
    print('entire ordered-capacity grid',total,'four-label profiles',covered,'failures inherited from maximal obstructions',inherited)
    print('exactly two graph-feasible failures of the four-label condition; additional cap01=0 check',sub)

if __name__=='__main__':main()
