"""Generate maximal red crossing matrices between the four disjoint blue triple cells."""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import permutations,product
from pathlib import Path
import argparse
from link_roles import graph6

@lru_cache(maxsize=None)
def orbit(u,v,m):
    return frozenset(sum(((m>>(i*v+j))&1)<<(pi*v+pj) for i,pi in enumerate(p) for j,pj in enumerate(q))
                     for p,q in product(permutations(range(u)),permutations(range(v))))
def domains(catalog):
    data=defaultdict(set)
    for line in Path(__file__).with_name('matching-catalog-check.txt').read_text().splitlines():
        n,num,digest=line.split();n=int(n);loc=catalog/f'r35_{n}.g6'
        raw=loc.read_bytes() if loc.exists() or n!=2 else b'A?\nA_\n'
        assert sha256(raw).hexdigest()==digest and len(raw.splitlines())==int(num)
        for text in raw.decode().splitlines():
            G=graph6(text);neighbors=[[j for j in range(n) if (v>>j)&1] for v in G]
            for a in range(n):
                for b in neighbors[a]:
                    x=[i for i in neighbors[a] if i!=b];y=[j for j in neighbors[b] if j!=a]
                    m=sum(((G[i]>>j)&1)<<(u*len(y)+v) for u,i in enumerate(x) for v,j in enumerate(y))
                    data[n,len(x)+1,len(y)+1].update(orbit(len(x),len(y),m))
    cmp=lambda m:-m.bit_count()
    for (n,a,b),masks in sorted(data.items()):
        top=[]
        for m in sorted(masks,key=cmp):
            if not any(m&u==m for u in top):top.append(m)
        for m in sorted(top):
            print(n,a,b,m,min(orbit(a-1,b-1,m)))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);args=p.parse_args()
    domains(args.catalog)
