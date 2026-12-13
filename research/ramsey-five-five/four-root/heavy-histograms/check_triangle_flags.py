"""Validate the degree-typed triangle identities on independently counted colored graphs."""
from collections import Counter
from itertools import combinations,permutations
from random import Random
from triangle_flags import add_flags,triple_types

def verify(seed):
    rng=Random(seed);nc=3+seed%3
    classes=list(range(nc))+[rng.randrange(nc) for _ in range(7)]
    n=tuple(classes.count(i) for i in range(nc))
    N=range(len(classes));pairs=list(combinations(N,2));color={e:rng.randrange(2) for e in pairs}
    mark=set();rng.shuffle(pairs)
    def edge(a,b):return tuple(sorted((a,b)))
    for a,b in pairs:
        if rng.randrange(3)==0:continue
        if any(color[edge(a,k)]==color[edge(b,k)]==color[a,b] and (edge(a,k) in mark or edge(b,k) in mark) for k in N if k not in (a,b)):continue
        mark.add((a,b))
    values={0:1};full={};load={};hload={}
    for b in range(2):
        for i in range(nc):
            xs=[]
            for v in N:
                if classes[v]!=i:continue
                p=[0]*nc;a=[0]*nc
                for u in N:
                    if u==v:continue
                    e=edge(u,v)
                    if color[e]==b:a[classes[u]]+=1;p[classes[u]]+=int(e in mark)
                x=len(values);values[x]=1;xs.append((x,p,a))
            full[b,i]=xs
        for j in range(nc):
            for k in range(j,nc):
                pp=[e for e in pairs if tuple(sorted(classes[x] for x in e))==(j,k)]
                if not pp:continue
                d=h=0
                for u,v in pp:
                    if color[u,v]!=b:continue
                    c=sum(color[edge(u,t)]==color[edge(v,t)]==b for t in N if t!=v and t!=u)
                    d+=c;h+=int((u,v) in mark)*c
                f=1+(j==k)
                load[b,j,k]=[(0,f*(d-(9*len(pp) if b else 0)))]
                hload[b,j,k]=[(0,f*h)]
    true=Counter()
    for tr in combinations(N,3):
        candidates=[]
        for order in permutations(tr):
            group=tuple(classes[v] for v in order)
            states=tuple(2*color[edge(u,v)]+int(edge(u,v) in mark) for u,v in combinations(order,2))
            candidates.append((group,states))
        true[min(candidates)]+=1
    groups=sorted({g for g,s in true})
    assigned=iter([true[g,s] for g in groups for s in triple_types(g)])
    def var(upper):
        z=len(values);values[z]=next(assigned);assert values[z]<=upper;return z
    def add(terms,lo,hi):
        truth=sum(values[z]*coef for z,coef in terms)
        assert (lo is None or truth>=lo) and (hi is None or truth<=hi),(seed,truth,lo,hi)
    add_flags(n,full,load,hload,var,add);assert next(assigned,None) is None

if __name__=='__main__':
    for seed in range(40):verify(seed)
    print('All heavy-marked triangle identities held on 40 directly counted colored graphs.')
