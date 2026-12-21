"""Check the two integer projections in IntegralTuples.md without a solver."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json

def verify(c):
    data=json.loads(Path(__file__).with_name(f'bad-axis-{c}.json').read_text())
    assert data['c']==c
    k=4-c
    points=[tuple(b) for b in data['B']]
    expected={(i,j) for i,j in product(range(k),repeat=2) if c or i!=j}
    assert set(points)==expected|{(i,i) for i in range(k,4)} and len(set(points))==len(points)
    association=[{int(b):set(t) for b,t in side.items()} for side in data['association']]
    for side,sets in enumerate(association):
        assert set(sets)=={i for i,b in enumerate(points) if b[side]<k}
        for j in range(k):
            classes=[sets[i] for i,b in enumerate(points) if b[side]==j]
            def label(p):
                a,b=divmod(p,3)
                return (a,b,(a+b)%3,(a-b)%3)[j]
            assert {tuple(sorted(x)) for x in classes}=={tuple(p for p in range(9) if label(p)==a) for a in range(3)}
    zero=Counter()
    pn=Counter()
    mixed=Counter()
    pair=Counter()
    zlines=0
    for desc,m in data['selected']:
        assert isinstance(m,int) and m>0
        tag,*fields=desc
        s=fields[-1]
        assert len(set(s))==len(s) and all(0<=i<len(points) for i in s)
        for side in (0,1):
            assert len({points[i][side] for i in s})==len(s)
        for i,j in combinations(sorted(s),2):
            pair[i,j]+=m
        if tag=='z':
            assert s
            zlines+=m
            for i in s:zero[i]+=m
        else:
            assert tag=='m'
            p,n=fields[:2]
            pn[p,n]+=m
            for i in s:
                for side,a in enumerate((p,n)):
                    assert a in association[side].get(i,set())
                    mixed[side,a,i]+=m
    assert zlines==52 and pn=={t:1 for t in product(range(9),repeat=2)}
    assert zero=={i:(6 if u<k else 7) for i,(u,_) in enumerate(points)}
    assert mixed=={(side,a,i):1 for side,x in enumerate(association) for i,S in x.items() for a in S}
    assert pair=={(i,j):1 for i,j in combinations(range(len(points)),2) if all(points[i][s]!=points[j][s] for s in (0,1))}
    print('verified exterior-line projection',c,zlines,len(pn))

if __name__=='__main__':
    verify(0)
    verify(1)
