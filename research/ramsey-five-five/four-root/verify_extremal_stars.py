"""Validate a partial 21-by-21 crossing matrix directly, independently of its SAT encoding."""
from itertools import combinations
import argparse,json
from pathlib import Path
from link_roles import graph6


def check(A,B,data):
    n=21;M=data['crossings'];HA={i for i in range(n) if A[i].bit_count()>=10};HB={i for i in range(n) if B[i].bit_count()>=10}
    labels=list(range(43));G={}
    for i,j in combinations(labels,2):
        if i==0:v=int(j<=21)
        elif j<=21:v=A[i-1]>>(j-1)&1
        elif i>21:v=1-(B[i-22]>>(j-22)&1)
        else:
            c=M[i-1][j-22];assert (c!='?')==((i-1 in HA) or (j-22 in HB));v=None if c=='?' else int(c)
        G[i,j]=v
    def color(a,b):return G[min(a,b),max(a,b)]
    for i in range(1,43):
        seen=[color(i,j) for j in labels if j!=i]
        assert seen.count(1)<=23 and seen.count(1)+seen.count(None)>=19
    for g,start,side,H in ((A,1,1,HA),(B,22,0,HB)):
        hats={}
        for i,j in combinations(range(n),2):
            if i not in H and j not in H:continue
            u,v=i+start,j+start;c=color(u,v);common=sum(color(u,x)==color(v,x)==c for x in labels if x!=u and x!=v)
            assert common<=13
            if c==side:assert common<=9
            if i in H and j in H:hats[i,j]=common
        for i in H:assert sum(c>=10 for pair,c in hats.items() if i in pair)<=1
    complete=0
    for s in combinations(labels,5):
        colors={G[e] for e in combinations(s,2)}
        if None in colors:continue
        complete+=1;assert colors=={0,1}
    return complete,sum(v is None for v in G.values())

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('graphs',type=Path);p.add_argument('directory',type=Path);z=p.parse_args();gs=list(map(graph6,z.graphs.read_text().splitlines()))
    for file in sorted(z.directory.glob('*.json')):
        raw=json.loads(file.read_text());a,b=map(int,file.stem.split('-'));num,missing=check(gs[a],gs[b],raw)
        print(a,b,'verified complete five-sets',num,'still unassigned crossings',missing)
