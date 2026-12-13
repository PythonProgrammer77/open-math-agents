"""Exact certificate for the marked-clique dichotomy and its equality-support classes."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from pathlib import Path
import argparse,json
from link_roles import graph6
from math import lcm

def run(root,table):
    data=json.loads(table.read_text());charges=data["charges"];scale=data["scale"]
    labels=[(c,a,b) for c in [0,10,11,12,13] for a in range(1,5) for b in range(a,5)]
    cost=dict(zip(labels,charges));appears=set();links=Counter();tight=Counter();N=0
    for c in range(14):
        if c<=2:graphs=[[0]*c]+([[2,1]] if c==2 else [])
        else:graphs=[graph6(s) for s in (root/f"r35_{c}.g6").read_text().splitlines()]
        for g in graphs:
            degrees=list(map(int.bit_count,g))
            flags=[(c if c>=10 else 0,*sorted((degrees[u],degrees[v]))) for u,v in combinations(range(c),2) if g[u]>>v&1]
            appears.update(flags)
            margin=sum(cost[f] for f in flags)-scale*(43*(2*c-19)+42*(c%2==0)+7-48*(c>=10))
            assert margin>=0
            N+=1
            if margin==0:links[c]+=1
    assert N==1030 and set(links)=={9,10,11,12,13}
    M=0
    for t in product(range(1,5),repeat=4):
        for heavy in [(),*((i,) for i in range(6)),(0,5),(1,4),(2,3)]:
            options=range(10,12) if len(heavy)==2 else range(10,14)
            for high in product(options,repeat=len(heavy)):
                marks=dict(zip(heavy,high));flags=[]
                for k,e in enumerate(combinations(range(4),2)):
                    flags.append((marks.get(k,0),*sorted(t[i] for i in range(4) if i not in e)))
                if not set(flags)<=appears:continue
                value=sum(cost[f] for f in flags)
                assert value<=0
                if value==0:tight[tuple(sorted(high))]+=1
                M+=1
    assert set(tight)=={(12,),(13,),(10,11),(11,11)}
    print(N,"catalog links;",M,"admissible labeled unwanted quartet types")
    print("edge codegrees in tight rows",dict(sorted(links.items())))
    print("heavy multisets in tight quartet rows",dict(sorted(tight.items())))
    print("exact integer scale",scale)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("catalog");ap.add_argument("charges");z=ap.parse_args()
    run(Path(z.catalog),Path(z.charges))
