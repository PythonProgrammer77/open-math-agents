"""Reconstruct all opposite-edge frames and audit population counts by Burnside's lemma."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations,product
from pathlib import Path
import argparse
from check_inputs import graph

V=range(4);edges=list(combinations(V,2));opposite=[tuple(x for x in V if x not in e) for e in edges]
actions=[(p,tuple(edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges)) for p in permutations(V)]


def source_options(catalog):
    opt=defaultdict(set)
    for n in range(2,14):
        graphs=[({1},{0})] if n==2 else [graph(t) for t in (catalog/f'r35_{n}.g6').read_text().splitlines()]
        for g in graphs:
            for i in range(n):
                for j in g[i]:
                    if i<j:opt[tuple(sorted((len(g[i]),len(g[j]))))].add(n)
    return opt


def min_d(t,c):
    return tuple(sum(c[q] for q,e in enumerate(edges) if i in e)-sum(t)+t[i] for i in V)


def recompute(catalog):
    opt=source_options(catalog);result=set();labeled=0
    for t in product(range(1,5),repeat=4):
        # Select one placement of the unique heavy matching. Its pair endpoints
        # and its two unordered pairs may be exchanged before considering edge labels.
        if not (t[0]<=t[1] and t[2]<=t[3] and t[:2]<=t[2:]):continue
        ts=tuple(sorted(t))
        canonical_maps=[p for perm,p in actions if tuple(t[x] for x in perm)==ts]
        choices=[]
        for (i,j),e in zip(opposite,edges):
            heavy=e in ((0,1),(2,3))
            choices.append([z for z in opt[tuple(sorted((t[i],t[j])))] if (z>=10)==heavy and z>=t[i]+t[j]])
        for c in product(*choices):
            if max(c)<12:continue
            lo=[max(18,v) for v in min_d(t,c)]
            if max(lo)>24 or sum(lo)>43+sum(c)-sum(t):continue
            labeled+=1
            root=ts+min(tuple(c[q] for q in perm) for perm in canonical_maps)
            result.add(root)
    print('complete small catalogs, fixed perfect matching and reversible endpoint order produced',labeled,'tuples and',len(result),'canonical frames')
    return result


@lru_cache(None)
def fixed_assignments(cycles,total):
    return sum(sum(z*k for z,(k,_,__) in zip(choice,cycles))<=total
               for choice in product(*(range(a,b+1) for k,a,b in cycles)))


def burnside(row):
    t,c=row[:4],row[4:];stab=[p for p,e in actions if tuple(t[i] for i in p)==t and tuple(c[q] for q in e)==c]
    lows=tuple(max(i,19) for i in min_d(t,c))
    highs=tuple(min(23,18+min(c[q] for q,e in enumerate(edges) if i in e)) for i in V)
    bound=43+sum(c)-sum(t);total=0
    for p in stab:
        remaining=set(V);cycles=[]
        while remaining:
            i=min(remaining);parts=[]
            while i in remaining:remaining.remove(i);parts.append(i);i=p[i]
            cycles.append((len(parts),max(lows[i] for i in parts),min(highs[i] for i in parts)))
        total+=fixed_assignments(tuple(sorted(cycles)),bound)
    assert total%len(stab)==0
    return total//len(stab),len(stab)


def main():
    p=argparse.ArgumentParser();p.add_argument('four',type=Path);p.add_argument('catalog',type=Path);a=p.parse_args()
    rows=[tuple(map(int,r.split())) for r in (a.four/'matching-frames.tsv').read_text().splitlines()]
    assert len(set(rows))==len(rows) and set(rows)==recompute(a.catalog)
    supplied={}
    for r in (a.four/'joined-tight-frames.tsv').read_text().splitlines()[1:]:
        vals=tuple(map(int,r.split()));supplied[vals[:10]]=vals[10]
    populations=Counter();group_sizes=Counter()
    for idx,row in enumerate(rows):
        count,stab=burnside(row)
        assert count==supplied.get(row,0),(idx,row,count)
        populations[bool(count)]+=1;group_sizes[stab]+=1
    print('frame stabilizer orders',sorted(group_sizes.items()))
    print('Burnside verified',sum(supplied.values()),'population orbits in',populations[True],'frames and',populations[False],'zero frames')


if __name__=='__main__':main()
