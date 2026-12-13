"""Independent orbit formula on unordered multisets of two labeled links."""
from collections import Counter,defaultdict
from itertools import combinations,permutations
from pathlib import Path
import sys
from link_roles import graph6
from marked_frames import automorphisms,inv,comp

def census(source):
    stabilizers=defaultdict(Counter);edges=Counter()
    for n in range(10,14):
        for line in (source/f'r35_{n}.g6').read_text().splitlines():
            g=graph6(line);aut=automorphisms(g)
            E=[{i,j} for i,j in combinations(range(n),2) if g[i]>>j&1]
            fixed=sum({a[i] for i in e}==e for a in aut for e in E)
            assert fixed%len(aut)==0;edges[n]+=fixed//len(aut)
            for v in range(n):
                if any(p[v]<v for p in aut):continue
                labels=[i for i in range(n) if g[v]>>i&1]
                H=frozenset(tuple(labels.index(p[i]) for i in labels) for p in aut if p[v]==v)
                stabilizers[len(labels)][H]+=1
    E=sum(edges.values());B=edges[10]+edges[11]
    print('opposite',E*(E+1)//2-B*(B+1)//2)
    for fixed_root in (False,True):
        total=0
        for s,types in sorted(stabilizers.items()):
            S=list(permutations(range(s)))
            fix={}
            for p in S:
                value=0
                for H,num in types.items():
                    terms=sum(comp(inv(q),comp(p,q)) in H for q in S)
                    assert terms%len(H)==0;value+=num*(terms//len(H))
                fix[p]=value
            G=[p for p in S if not fixed_root or p[0]==0]
            numerator=sum(fix[p]**2+fix[comp(p,p)] for p in G)
            assert numerator%(2*len(G))==0
            total+=numerator//(2*len(G))
        print('adjacent',fixed_root,total)
if __name__=="__main__":census(Path(sys.argv[1]))
