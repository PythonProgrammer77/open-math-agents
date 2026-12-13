"""Independently verify all seven fixed-stratum roles and the two actual-donor examples."""
from collections import defaultdict
from itertools import combinations,permutations
from pathlib import Path
import argparse,json
from cap_orbits import E,audit_witness


def graph(raw):
    size=ord(raw[0])-63;adj=[set() for _ in range(size)]
    bits=''.join(format(ord(x)-63,'06b') for x in raw[1:]);pos=0
    for j in range(size):
        for i in range(j):
            if bits[pos]=='1':adj[i].add(j);adj[j].add(i)
            pos+=1
    return adj


def cardinality(a,b,mask):
    pairs=[(x,y) for x in range(a) for y in range(b) if mask>>(x*b+y)&1]
    for size in reversed(range(a+1)):
        if any(len({x for x,y in p})==len({y for x,y in p})==size for p in combinations(pairs,size)):
            return size
    assert False


def main():
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('observed',type=Path)
    p.add_argument('out',type=Path);a=p.parse_args()
    records=[r for r in json.loads(a.observed.read_text()) if r['mode']=='actual_donors']
    needs=set();actual={}
    for r in records:
        for (i,j),(m,n,h,nu,max_nu) in zip(E,r['actual_matrices_and_roles']):
            needs.add((r['s'][i],r['s'][j],n,h,m))
    offered=defaultdict(set)
    for n in range(2,14):
        words=['A?','A_'] if n==2 else (a.catalog/f'r35_{n}.g6').read_text().splitlines()
        for index,raw in enumerate(words,1):
            g=graph(raw);h=sum(map(len,g))//2
            for x in range(n):
                for y in g[x]:
                    A=g[x]-{y};B=g[y]-{x};u,v=len(A),len(B)
                    if (u,v) not in ((2,2),(2,3),(3,3)):continue
                    for rows in permutations(sorted(A)):
                        for cols in permutations(sorted(B)):
                            mask=sum(1<<(s*v+t) for s,i in enumerate(rows) for t,j in enumerate(cols) if i in g[j])
                            offered[u,v,n,h].add(mask)
                            key=u,v,n,h,mask
                            if key in needs and key not in actual:
                                actual[key]=dict(order=n,source_graph=index,graph6=raw,tip_x=x,tip_y=y,row_labels=rows,column_labels=cols,matrix=mask)
    assert set(actual)==needs
    caps={key:max(cardinality(key[0],key[1],m) for m in matrices) for key,matrices in offered.items()}
    critical={k[2:]:sorted(ms) for k,ms in offered.items() if k[:2]==(2,3) and caps[k]<=1}
    assert set(critical)=={(7,7),(8,8),(9,10),(9,17),(10,12),(11,15),(12,20)}
    all_masks=sorted({m for ms in critical.values() for m in ms})
    assert all((m&7)==0 or (m&56)==0 for m in all_masks)
    print('seven fixed (n,h) strata with a 2 by 3 matrix of maximum matching at most one')
    for k,v in sorted(critical.items()):print(k,v)
    print('union of',len(all_masks),'labeled matrices',all_masks,'each has a zero row')
    verified=[]
    for r in records:
        edges=[];sources=[]
        for (i,j),(m,n,h,nu,max_nu) in zip(E,r['actual_matrices_and_roles']):
            u,v=r['s'][i],r['s'][j];key=u,v,n,h,m
            assert cardinality(u,v,m)==nu and caps[key[:4]]==max_nu
            g=actual[key];donor=graph(g['graph6'])
            assert len(donor)==n and sum(map(len,donor))==2*h
            assert set(g['row_labels'])==donor[g['tip_x']]-{g['tip_y']}
            assert set(g['column_labels'])==donor[g['tip_y']]-{g['tip_x']}
            for x,z in enumerate(g['row_labels']):
                for y,w in enumerate(g['column_labels']):
                    assert bool(m>>(x*v+y)&1)==(w in donor[z])
                    if w in donor[z]:edges.append(((i,x),(j,y)))
            sources.append(g)
        audit_witness(r['s'],r['cap'],edges);print('verified actual six-donor counterexample',r['s'],r['cap'],len(edges),'red edges')
        verified.append(dict(s=r['s'],cap=r['cap'],matrices=[m[0] for m in r['actual_matrices_and_roles']],donors=sources,red_edges=edges))
    a.out.write_text(json.dumps(verified,indent=1)+'\n')

if __name__=='__main__':main()
