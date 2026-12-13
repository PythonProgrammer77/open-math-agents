"""Intrinsic enumeration of the unique two-saturated (4,5;22,112) graph."""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import argparse,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from link_roles import graph6
from marked_frames import automorphisms


def group_orbits(family,group):
    pending={tuple(sorted(x)) for x in family};orbits=[]
    while pending:
        rep=min(pending);orbit={tuple(sorted(p[i] for i in rep)) for p in group};assert orbit<=pending;pending-=orbit
        orbits.append((list(rep),len(orbit)))
    return orbits


def subgraph(g,vs):
    return [sum(1<<j for j,w in enumerate(vs) if (g[v]>>w)&1) for v in vs]


def polynomial(g,col):
    n=len(g);groups=[list(combinations(range(n),1))];counts=[1,n]
    for size in range(2,6):
        nexts=[q+(z,) for q in groups[-1] for z in range(q[-1]+1,n) if all(((g[w]>>z)&1)==col for w in q)]
        counts.append(len(nexts));groups.append(nexts)
        if not nexts:break
    return counts,groups


def main(f,out):
    raw=f.read_text().strip();g=graph6(raw);degrees=[x.bit_count() for x in g];a,b=[i for i,d in enumerate(degrees) if d==13]
    group=list(automorphisms(g));assert all(sorted(p)==list(range(22)) and all(((g[i]>>j)&1)==((g[p[i]]>>p[j])&1) for i,j in combinations(range(22),2)) for p in group)
    U=[i for i in range(22) if i!=b and (g[a]>>i)&1 and not (g[b]>>i)&1];V=[i for i in range(22) if i!=a and (g[b]>>i)&1 and not (g[a]>>i)&1];C=[i for i in range(22) if g[a]&g[b]&(1<<i)]
    assert len(C)==4 and len(U)==len(V)==8 and sum((g[x]>>y)&1 for x,y in combinations(C,2))==0
    pc,c=polynomial(g,1);pi,ind=polynomial(g,0)
    sides=[]
    for block in (U,V):
        h=subgraph(g,block);hdeg=[r.bit_count() for r in h];ct,t=polynomial(h,1);ci,ins=polynomial(h,0)
        sides.append(dict(degrees=hdeg,edges=sum(hdeg)//2,cliques=ct,independent=ci,automorphisms=len(list(automorphisms(h)))))
    assert sides[0]['edges']==sides[1]['edges']
    crossed=[sum((g[i]>>j)&1 for j in V) for i in U]
    rec=dict(graph6=raw,order=22,degrees=dict(Counter(degrees)),tips=[a,b],left=U,right=V,common=C,
        red_cliques=pc,independent_sets=pi,automorphisms=group,vertex_orbits=group_orbits(c[0],group),
        edge_orbits=group_orbits(c[1],group),triangle_orbits=group_orbits(c[2],group),blue_four_orbits=group_orbits(ind[3],group),
        sides=sides,cross_edges=sum(crossed),cross_degrees=[crossed,[sum((g[j]>>i)&1 for i in U) for j in V]],
        blue_four_incidences=[sum(x in q for q in ind[3]) for x in range(22)],red_triangle_incidences=[sum(x in q for q in c[2]) for x in range(22)])
    out.write_text(json.dumps(rec,indent=2)+'\n');print('tips',a,b,'aut',len(group),'vertex orbits',rec['vertex_orbits']);print('red cliques',pc,'independent',pi,'orbits for edges,triangles,blue-fours',len(rec['edge_orbits']),len(rec['triangle_orbits']),len(rec['blue_four_orbits']));print('exclusive shores',sides,'cross-edges',sum(crossed),'cross degree sequences',rec['cross_degrees'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('graph',type=Path);p.add_argument('out',type=Path);a=p.parse_args();main(a.graph,a.out)
