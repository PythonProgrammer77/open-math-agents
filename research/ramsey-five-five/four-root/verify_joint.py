"""Recheck a complete 43-vertex assignment directly from graph6."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json,sys
from pathlib import Path
from link_roles import graph6

point=json.loads(Path(sys.argv[1]).read_text())
g=graph6(Path(sys.argv[2]).read_text().strip());n=len(g);assert n==43
labels=[sum(1<<i for i in range(4) if g[v]>>i&1) for v in range(4,43)]
assert list(Counter(labels)[p] for p in range(15))==point['populations']
assert all(row.bit_count()==point['regular'] for row in g)
def count(mask):
    return sum((g[i]&mask).bit_count() for i in range(n) if mask>>i&1)//2
t=[sum(all(g[v]>>i&1 for i in range(4) if i!=j) for v in range(n)) for j in range(4)]
c=[(g[i]&g[j]).bit_count() for i,j in combinations(range(4),2)]
hs=[count(g[i]&g[j]) for i,j in combinations(range(4),2)]
assert t==point['t'] and c==point['c']
score=sum(F(2*cc-19,h) for cc,h in zip(c,hs));assert score>=F(3,67)
colorings=Counter()
for S in combinations(range(n),5):
    cols={g[i]>>j&1 for i,j in combinations(S,2)}
    if len(cols)==1:
        p={labels[v-4] for v in S if v>=4}
        colorings[next(iter(cols)),len(p),sum(v<4 for v in S)]+=1
assert sum(colorings.values())>0
print('root degrees',point['regular'],'triangle links',t,'edge links',c,'link edge counts',hs,'score',score)
print('bad five-sets',sum(colorings.values()),'meeting the four roots',sum(v for (a,b,k),v in colorings.items() if k))
print('by red bit, number of distinct exterior cells and vertices among four roots',sorted(colorings.items()))
