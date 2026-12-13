"""Synchronize the six link graphs by covering the four exterior triple cells with four red cliques."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from hashlib import sha256
import argparse
from link_roles import graph6
E=tuple(combinations(range(4),2))

@lru_cache(maxsize=None)
def matching(row,m):
    if not row:return 0
    best=matching(row[1:],m)
    avail=row[0]&m
    while avail:
        one=avail&-avail;avail-=one
        best=max(best,1+matching(row[1:],m^one))
    return best

def capacity(catalog):
    all_roles=defaultdict(set);digest=Path(__file__).with_name('matching-catalog-check.txt')
    for line in digest.read_text().splitlines():
        n,count,h=line.split();n=int(n);f=catalog/f'r35_{n}.g6'
        raw=f.read_bytes() if n!=2 or f.exists() else b'A?\nA_\n'
        assert sha256(raw).hexdigest()==h and len(raw.splitlines())==int(count)
        for s in raw.decode().splitlines():
            G=graph6(s);N=[[v for v in range(n) if (r>>v)&1] for r in G]
            for i,j in combinations(range(n),2):
                if j not in N[i]:continue
                X=[v for v in N[i] if v!=j];Y=[w for w in N[j] if w!=i]
                rows=tuple(sum(((G[v]>>w)&1)<<k for k,w in enumerate(Y)) for v in X)
                nu=matching(rows,(1<<len(Y))-1)
                assert nu>=max(0,len(X)+len(Y)-4)
                all_roles[n,len(X),len(Y)].add(nu);all_roles[n,len(Y),len(X)].add(nu)
    return {k:(min(v),max(v)) for k,v in all_roles.items()}

@lru_cache(maxsize=None)
def requirements(s):
    candidates={}
    options=[[m for m in range(16) if m.bit_count()==v] for v in s]
    for placement in product(*options):
        load=tuple((placement[i]&placement[j]).bit_count() for i,j in E)
        candidates.setdefault(load,placement)
    minimal=[]
    for load,placement in sorted(candidates.items(),key=lambda v:sum(v[0])):
        if not any(all(x<=y for x,y in zip(prev,load)) for prev,_ in minimal):minimal.append((load,placement))
    return minimal

@lru_cache(maxsize=None)
def witness(s,limits):
    return next((m for loads,m in requirements(s) if all(a<=b for a,b in zip(loads,limits))),None)

def run(catalog,frames,out):
    roles=capacity(catalog)
    counts=defaultdict(Counter);geometry={};cases={}
    with frames.open() as f:
        next(f)
        for line in f:
            b,*v=map(int,line.split());s=tuple(x-1 for x in v[:4]);c=v[4:10]
            universal=tuple(max(0,s[i]+s[j]-4) for i,j in E)
            lohi=[roles[c[5-k],s[i],s[j]] for k,(i,j) in enumerate(E)]
            lo,hi=zip(*lohi)
            status=0
            for threshold in (universal,lo,hi):
                placement=witness(s,tuple(threshold))
                if placement is not None:break
                status+=1
            counts[b,status]['frames']+=1;counts[b,status]['tables']+=v[-1]
            case=(s,universal,lo,hi);geometry[case]=status,placement
            cases.setdefault((b,status),tuple(v[:10]))
    with out.open('w') as outp:
        print('t0 t1 t2 t3 minimum_matching_01_02_03_12_13_23 maximum_matching_01_02_03_12_13_23 tier masks',file=outp)
        for (s,_,lo,hi),(status,placement) in sorted(geometry.items()):
            print(*(1+x for x in s),*lo,*hi,status,*(placement if placement is not None else [-1]*4),file=outp)
    print('0=Ramsey matching bound; 1=all six actual donors; 2=some donor choices; 3=no four-label matching cover')
    for k,z in sorted(counts.items()):print(*k,z['frames'],z['tables'],cases[k])
    print('matching profiles',len(geometry))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('frames',type=Path);p.add_argument('profiles',type=Path);a=p.parse_args()
    run(a.catalog,a.frames,a.profiles)
