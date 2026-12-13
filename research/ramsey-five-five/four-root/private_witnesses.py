"""Build small explicit witnesses for the full private-class cardinality projection."""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from link_roles import graph6


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask>>i&1]


def mask_of(points):
    return sum(1<<i for i in points)


def admissible(n):
    return {(u,v,s) for v in range(9) for u in range(v+1) for s in range(min(3,u)+1) if u+v-s<=n} - ({(8,8,1)} if n==17 else set())


def build(graph,needed):
    n=len(graph)
    @lru_cache(None)
    def independent(m):
        if not m:return True
        i=(m&-m).bit_length()-1
        return not (m&graph[i]) and independent(m&(m-1))
    @lru_cache(None)
    def clean(m):
        if not m:return True
        i=(m&-m).bit_length()-1
        return independent(m&graph[i]) and clean(m&(m-1))
    maxima=[m for m in range(1<<n) if clean(m) and all(not clean(m|(1<<i)) for i in range(n) if not (m>>i)&1)]
    witnesses={}
    for left in maxima:
        for right in maxima:
            both=left&right;combined=(left|right).bit_count();ia={}
            for s in range(4):
                ia[s]=next((mask_of(t) for t in combinations(bits(both),s) if independent(mask_of(t))),None)
            for u,v,s in tuple(needed):
                if u>left.bit_count() or v>right.bit_count() or u+v-s>combined or ia[s] is None:continue
                shared=ia[s];a=(bits(left&~right)+bits(both&~shared))[:u-s]
                A=mask_of(a)|shared;B=mask_of(bits(right&~A)[:v-s])|shared
                assert (A&B)==shared and (A.bit_count(),B.bit_count())==(u,v)
                witnesses[(u,v,s)]=[A,B];needed.remove((u,v,s))
            if not needed:return witnesses
    return witnesses


def make(catalog,out):
    rows=[]
    for n in (15,16,17):
        needed=admissible(n)
        for raw in (catalog/f'r44_{n}.g6').read_text().splitlines():
            for key,(a,b) in build(graph6(raw),needed).items():rows.append([n,*key,raw,a,b])
            if not needed:break
        assert not needed,(n,needed)
    out.write_text(json.dumps(sorted(rows),separators=(',',':'))+'\n')


def verify(out):
    rows=json.loads(out.read_text());present=set();checked={}
    for n,u,v,s,raw,a,b in rows:
        assert (n,u,v,s) not in present;present.add((n,u,v,s));g=graph6(raw)
        if raw not in checked:
            assert len(g)==n
            for q in combinations(range(n),4):
                e=sum((g[i]>>j)&1 for i,j in combinations(q,2));assert 0<e<6
            checked[raw]=n
        assert 0<=a<1<<n and 0<=b<1<<n and (a.bit_count(),b.bit_count(),(a&b).bit_count())==(u,v,s)
        for mask in (a,b):
            for q in combinations(bits(mask),3):assert not all((g[i]>>j)&1 for i,j in combinations(q,2))
        assert not any((g[i]>>j)&1 for i,j in combinations(bits(a&b),2))
    assert present=={(n,*k) for n in (15,16,17) for k in admissible(n)}
    for n in range(15):assert admissible(n)<=admissible(15)
    print('Verified',len(rows),'explicit subset-pair witnesses on',len(checked),'graphs. Every naturally admissible profile below order 15 follows by deletion. The sole missing order-17 profile is checked separately on Paley(17).')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('file',type=Path);ap.add_argument('--build',type=Path);args=ap.parse_args()
    if args.build:make(args.build,args.file)
    verify(args.file)
