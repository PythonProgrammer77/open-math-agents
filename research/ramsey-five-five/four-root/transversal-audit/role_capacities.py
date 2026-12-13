"""Profile tip-to-tip crossing matrices by donor order and total edge count."""
from collections import Counter,defaultdict
from itertools import combinations,permutations
from pathlib import Path
import argparse


def neighbors(raw):
    n=ord(raw[0])-63;rows=[set() for _ in range(n)]
    bits=''.join(format(ord(v)-63,'06b') for v in raw[1:])
    pos=0
    for j in range(n):
        for i in range(j):
            if bits[pos]=='1':rows[j].add(i);rows[i].add(j)
            pos+=1
    return rows


def matching(g,X,Y):
    # Hall deficiency gives the exact matching number in this bipartite graph.
    vals=[]
    for k in range(len(X)+1):
        for S in combinations(X,k):
            N=set().union(*(g[x] for x in S))&Y
            vals.append(len(X)-len(S)+len(N))
    nu=min(vals)
    # Independent direct matching test. A tuple of vertices in Y attains it.
    perfect=lambda k:any(all(v in g[u] for u,v in zip(U,V)) for U in combinations(X,k) for V in permutations(Y,k))
    assert perfect(nu) and (nu==min(len(X),len(Y)) or not perfect(nu+1))
    return nu


def make(catalog):
    roles=defaultdict(set);coarse=defaultdict(set);seen=0
    for n in range(2,14):
        words=['A?','A_'] if n==2 else (catalog/f'r35_{n}.g6').read_text().splitlines()
        for word in words:
            g=neighbors(word);assert len(g)==n;h=sum(map(len,g))//2
            for x,y in combinations(range(n),2):
                if y not in g[x]:continue
                X=g[x]-{y};Y=g[y]-{x};assert not X&Y
                a,b=sorted((len(X),len(Y)));nu=matching(g,X,Y)
                assert nu>=a+b-4
                roles[n,a,b,h].add(nu);coarse[n,a,b].add(nu);seen+=1
    assert {(k,max(v)) for k,v in coarse.items() if max(v)<min(k[1:])}=={((11,1,1),0),((13,3,3),2)}
    print('catalog edges examined',seen,'unordered-size roles',len(coarse),'with specified h',len(roles))
    print('unspecified h exceptions',[(k,max(v)) for k,v in sorted(coarse.items()) if max(v)<min(k[1:])])
    return roles


def main():
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();roles=make(a.catalog)
    with a.out.open('w') as f:
        print('n s1 s2 h min_matching max_matching',file=f)
        for key,v in sorted(roles.items()):print(*key,min(v),max(v),file=f)
    deficient=defaultdict(list)
    for (n,s,t,h),v in sorted(roles.items()):
        if max(v)<s:deficient[n,s,t,max(v)].append(h)
    print('deficient h-conditioned roles',sum(map(len,deficient.values())),'across',len(deficient),'order/part-size/capacity groups')
    for k,v in sorted(deficient.items()):print(*k,','.join(map(str,v)))

if __name__=='__main__':main()
