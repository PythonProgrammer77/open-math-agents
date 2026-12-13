"""Replay two-link private projection witnesses by independent color-preserving canonical labeling."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import chain,combinations,permutations,product
from pathlib import Path
import argparse
from link_roles import graph6


def points(m):
    return [i for i in range(m.bit_length()) if m>>i&1]


@lru_cache(None)
def canon(rows,s):
    n=len(rows);shared=(1<<s)-1
    classes=[tuple(x for x in range(n) if bool(shared>>x&1)==b) for b in (True,False)]
    classes=[c for c in classes if c]
    while True:
        out=[]
        for block in classes:
            groups=defaultdict(list)
            for x in block:groups[tuple(sum((rows[x]>>y)&1 for y in c) for c in classes)].append(x)
            out.extend(tuple(groups[k]) for k in sorted(groups))
        if len(out)==len(classes):break
        classes=out
    codes=[]
    for blocks in product(*(permutations(c) for c in classes)):
        order=tuple(chain.from_iterable(blocks));code=0
        for i,v in enumerate(order):
            for w in order[:i]:code=2*code+((rows[v]>>w)&1)
        codes.append(code)
    return n,s,min(codes)


def flagged(g,A,S):
    verts=points(S)+points(A&~S)
    rows=tuple(sum(1<<j for j,w in enumerate(verts) if (g[v]>>w)&1) for v in verts)
    return canon(rows,S.bit_count())


def link_roles(source):
    roles=defaultdict(set)
    counts=[2,3,7,13,32,71,179,290,313,105,12,1]
    for n,tally in enumerate(counts,2):
        raw=['A?','A_'] if n==2 else (source/f'r35_{n}.g6').read_text().splitlines()
        assert len(raw)==tally
        for line in raw:
            g=graph6(line)
            for i in range(n):
                for l in points(g[i]):
                    A=((1<<n)-1)&~(g[i]|1<<i);S=A&g[l]
                    roles[S.bit_count(),A.bit_count(),g[i].bit_count()].add(flagged(g,A,S))
    return roles


def main(source,witness):
    roles=link_roles(source);actual=set();graphs={}
    for line in witness.read_text().splitlines():
        pn,sn,un,an,vn,bn,raw,am,bm=line.split();p,s,u,a,v,b,A,B=map(int,(pn,sn,un,an,vn,bn,am,bm))
        key=(p,s,u,a,v,b);assert key not in actual;actual.add(key)
        if raw not in graphs:
            g=graph6(raw);graphs[raw]=g
            for q in combinations(range(p),4):assert 0<sum((g[x]>>y)&1 for x,y in combinations(q,2))<6
        g=graphs[raw];S=A&B
        assert len(g)==p and 0<=A<1<<p and 0<=B<1<<p and u==A.bit_count() and v==B.bit_count() and s==S.bit_count()
        assert flagged(g,A,S) in roles[s,u,a] and flagged(g,B,S) in roles[s,v,b]
    wanted={(p,s,u,a,v,b) for s,u,a in roles for t,v,b in roles for p in (16,17) if t==s and (u,a)<=(v,b) and u+v-s<=p}
    missing=wanted-actual
    assert actual<=wanted and missing=={(17,1,8,1,8,1),(17,1,8,1,8,2),(17,1,8,2,8,2),(17,2,8,3,8,3)}
    residues={x*x%17 for x in range(1,17)};g=[sum(1<<j for j in range(17) if (i-j)%17 in residues) for i in range(17)]
    triangles=[(1<<a)|(1<<b)|(1<<c) for a,b,c in combinations(range(17),3) if (g[a]>>b)&1 and (g[b]>>c)&1 and (g[c]>>a)&1]
    sets=[sum(1<<i for i in q) for q in combinations(range(17),8)]
    sets=[A for A in sets if not any((A&T)==T for T in triangles)]
    assert len(sets)==51 and all((x&y).bit_count()!=1 for x in sets for y in sets)
    counts=Counter();union=Counter()
    for v,w in combinations(range(17),2):
        if (g[v]>>w)&1:continue
        S=(1<<v)|(1<<w);choices=[A for A in sets if (A&S)==S and flagged(g,A,S) in roles[2,8,3]]
        counts[len(choices)]+=1
        for A in choices:
            for B in choices:union[(A&B).bit_count()]+=1;assert (A&B)!=S
    print(len(wanted),'catalog-admissible ordered-by-role profiles at orders 16 and 17;',len(actual),'explicit private witnesses verified on',len(graphs),'graphs.')
    print('All four absent profiles independently checked. Extra degree-three tip role has',len(roles[2,8,3]),'marked isomorphism types; allowed sets per Paley nonedge',dict(counts),'; ordered intersections',dict(sorted(union.items())))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('catalog',type=Path);ap.add_argument('witnesses',type=Path);a=ap.parse_args();main(a.catalog,a.witnesses)
