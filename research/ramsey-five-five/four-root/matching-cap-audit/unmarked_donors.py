"""Determine the two exceptional cases when a graph is fixed but its marked edge is free."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations,permutations
from pathlib import Path
import argparse,json
from cap_orbits import E,audit_witness
from donor_check import graph,cardinality


@lru_cache(None)
def orbit(a,b,mask):
    edges=[(i,j) for i in range(a) for j in range(b) if mask>>(i*b+j)&1]
    return {sum(1<<(P[i]*b+Q[j]) for i,j in edges) for P in permutations(range(a)) for Q in permutations(range(b))}


def families(folder):
    pool=defaultdict(dict);badroles=[]
    for n in range(2,14):
        words=['A?','A_'] if n==2 else (folder/f'r35_{n}.g6').read_text().splitlines()
        for nd,txt in enumerate(words,1):
            G=graph(txt);here=defaultdict(set)
            for v in range(n):
                for w in G[v]:
                    A=sorted(G[v]-{w});B=sorted(G[w]-{v});a,b=len(A),len(B)
                    if (a,b) not in ((2,2),(2,3),(3,3)):continue
                    mask=sum(1<<(i*b+j) for i,x in enumerate(A) for j,y in enumerate(B) if y in G[x])
                    here[a,b].update(orbit(a,b,mask))
            for (a,b),masks in here.items():
                peak=max(cardinality(a,b,m) for m in masks)
                if (a,b)==(2,3) and peak<=1 and any(m&7 and m&56 for m in masks):
                    badroles.append((n,nd,sum(map(len,G))//2,sorted(masks)))
                for lim in range(peak,4):
                    for m in masks:pool[a,b,lim].setdefault(m,(n,nd,txt,peak))
    return pool,badroles


def complete(s,cap,pool):
    profiles=[];domains=[]
    for (i,j),c in zip(E,cap):
        a,b=s[i],s[j];allowed=pool[a,b,c];domains.append(allowed)
        groups=sorted(allowed,key=lambda m:(m.bit_count(),m),reverse=True)
        profiles.append([next((m for m in groups if m&z==z),-1) for z in range(1<<(a*b))])
    vs=[(i,j) for i,n in enumerate(s) for j in range(n)]
    incident=[[(E.index((i,j)),1<<(a*s[j]+b)) for (i,a),(j,b) in combinations(five,2) if i!=j] for five in combinations(vs,5)]
    closed=set();visited=0
    def walk(req):
        nonlocal visited
        if req in closed:return None
        visited+=1;chosen=[p[z] for p,z in zip(profiles,req)];todo=None
        for five in incident:
            if any(chosen[k]&x for k,x in five):continue
            candidates=[(k,req[k]|x) for k,x in five if profiles[k][req[k]|x]!=-1]
            if todo is None or len(candidates)<len(todo):todo=candidates
            if not candidates:break
        if todo is None:return chosen
        for k,z in todo:
            ans=walk(req[:k]+(z,)+req[k+1:])
            if ans is not None:return ans
        closed.add(req);return None
    ans=walk((0,)*6)
    if ans is None:return None,visited
    reds=[];donors=[]
    for (i,j),m,table in zip(E,ans,domains):
        for a in range(s[i]):
            for b in range(s[j]):
                if m>>(a*s[j]+b)&1:reds.append(((i,a),(j,b)))
        order,index,txt,peak=table[m];donors.append(dict(order=order,index=index,graph6=txt,maximum_matching=peak,matrix=m))
    audit_witness(s,cap,reds)
    return donors,visited


def main():
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    pool,bad=families(a.catalog);print('individual unmarked graph roles with capacity one and a two-sided column',len(bad))
    print('first three such roles',bad[:3])
    res=[]
    for s,c in (((2,2,3,3),(1,1,1,1,1,2)),((2,3,3,3),(1,1,1,2,2,2))):
        ans,n=complete(s,c,pool);print(s,c,'SAT' if ans else 'UNSAT','states',n)
        res.append(dict(s=s,cap=c,status='SAT' if ans else 'UNSAT',work=n,sources=ans))
    a.out.write_text(json.dumps(res,indent=1)+'\n')

if __name__=='__main__':main()
