"""Exhaust all 85-degree-sum exterior traces, adding each marked blue-edge link."""
from hashlib import sha256
from collections import Counter
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,permutations,product
from pathlib import Path
import argparse
from check_19 import HERE,PAIRS,MATCH,dimensions,decoded

def all_counts(dim,D,match):
    a,scap,J=dim;b=[D[i]-1-a[i] for i in range(4)];W=sum(b)
    cap=[(13 if p in match else 9)-42+D[i]+D[j]-J[t] for t,p in enumerate(PAIRS) for i,j in [p]]
    gamma=W-46+sum(scap)
    if min(*cap,*scap,gamma)<0:return
    def grow(k,rem,allowed,n,left,labels):
        if k<5:
            mask=(7,11,13,14,15)[k];V=[j for j in range(4) if mask>>j&1];P=[t for t,(i,j) in enumerate(PAIRS) if i in V and j in V];cost=len(V)-2
            lim=min(n,left//cost,*(rem[i] for i in V),*(allowed[t] for t in P))
            for v in range(lim+1):
                if v:labels[mask]=v
                yield from grow(k+1,[val-v*(i in V) for i,val in enumerate(rem)],[val-v*(i in P) for i,val in enumerate(allowed)],n-v,left-v*cost,labels)
                labels.pop(mask,None)
            return
        edges=sum(rem)-n;sing=n-edges
        if edges<0 or not 0<=sing<=sum(scap):return
        for si in product(*(range(x+1) for x in scap)):
            if sum(si)!=sing:continue
            d0,d1,d2,d3=[v-w for v,w in zip(rem,si)]
            if min(d0,d1,d2,d3)<0 or (d0+d1+d2+d3)%2:continue
            t=(d0+d1+d2-d3)//2
            for x in range(max(0,t-d2),min(allowed[0],allowed[5]+t-d2)+1):
                for y in range(max(0,t-d1,d0-allowed[2]-x,t-allowed[3]-x),min(allowed[1],allowed[4]+t-d1,d0-x,t-x)+1):
                    vals=(x,y,d0-x-y,t-x-y,d1-t+y,d2-t+x);arr=[0]*16
                    for z,m in enumerate(si):arr[1<<z]=m
                    for (i,j),v in zip(PAIRS,vals):arr[(1<<i)|(1<<j)]=v
                    for m,v in labels.items():arr[m]=v
                    assert sum(arr)==23
                    yield tuple(arr)
    yield from grow(0,b,cap,23,gamma,{})

HASHES={3: '1253627ea234419487dd90660025bdd5057eeda4aef768cc95bc76f10a564816', 4: '654cd1336b6ef4c61c10055c3c429cf3ea07b7a13edea46d96deb815458eac1e', 5: '3a1d59ecda3a831ee23ef8d16aed63800c2120e25830e1d742828b91c7e17d7d', 6: 'e93e46f7100d26157f7a63106f9b32a05480f6fa0c70fd41a940bd124b2b6ec6', 7: 'db838eedffe06069481e392fb6635c616a38a3c42bd130ba945b51b9b47a7ac2', 8: '6832892b9953c2dbb34a2bd9c9e4b3e1c38bad272993925c46a65f21f1d0f807', 9: '3246c40dc444a248ae9199625abe16a984f630cf3d5f1ff1528e4409ff0c80cb', 10: '194d2f95511f562e44a4137b1b91633f182e2adb14e7ea6880fa1b052bcbb3bb', 11: 'd5c52b2209e25080868adeef2dd52fa32835e5143208aceef129332c9184f16e', 12: '322e7a54e67f4201bd37998ab420afb3eee41b1dcd6b277b7f055bda152da95e', 13: 'eb4d3f787f07ed14c0a82a83bee170ed096c24b6a7e971fded185ca1a760798f'}

def raw_graph(row):
    n=row[0]-63;g=[0]*n
    for v in range(n):
        for u in range(v):
            p=v*(v-1)//2+u
            if (row[1+p//6]-63)&(32>>(p%6)):g[u]|=1<<v;g[v]|=1<<u
    return tuple(g)
def signature(g,q,ij,rows):
    i,j=ij;k,l=[r for r in range(4) if r not in ij]
    old=[q[k],q[l]]+[v for v in range(19) if v not in q and v not in g[q[i]] and v not in g[q[j]]]
    sg=tuple(sum(1<<y for y,w in enumerate(old) if x!=y and w not in g[v]) for x,v in enumerate(old))
    roles=Counter(((sg[z]&1)>0)+2*((sg[z]&2)>0) for z in range(2,len(old)))
    for mask,n in enumerate(rows):
        if n and not(mask>>i&1 or mask>>j&1):
            role=int(not(mask>>k&1))+2*int(not(mask>>l&1));roles[role]+=n
    return sg,tuple(roles[x] for x in range(4))
@lru_cache(None)
def donors(folder,n):
    raw=(Path(folder)/f'r35_{n}.g6').read_bytes();assert sha256(raw).hexdigest()==HASHES[n]
    return tuple(raw_graph(row) for row in raw.splitlines())
@lru_cache(None)
def accepts(folder,sg,roles):
    n=sum(roles)+2
    def extend(h,xy):
        x,y=xy
        cand={z:[w for w in range(n) if w not in xy and ((h[w]>>x)&1)==(sg[z]&1) and ((h[w]>>y)&1)==((sg[z]>>1)&1)] for z in range(2,len(sg))}
        order=sorted(cand,key=lambda z:len(cand[z]))
        def visit(p,chosen):
            if p==len(order):return True
            z=order[p]
            for w in cand[z]:
                if w in chosen.values():continue
                if any(((sg[z]>>v)&1)!=((h[w]>>t)&1) for v,t in chosen.items()):continue
                chosen[z]=w
                if visit(p+1,chosen):return True
                del chosen[z]
            return False
        return visit(0,{})
    for h in donors(folder,n):
        for x in range(n):
            for y in range(n):
                if not h[x]>>y&1:continue
                counts=Counter(((h[w]>>x)&1)+2*((h[w]>>y)&1) for w in range(n) if w not in (x,y))
                if tuple(counts[i] for i in range(4))==roles and extend(h,(x,y)):return True
    return False
def main():
    cli=argparse.ArgumentParser();cli.add_argument('--catalog',type=Path,required=True);cli.add_argument('--sum',type=int,default=85);cli.add_argument('--output',type=Path);a=cli.parse_args();folder=str(a.catalog)
    digest=Counter()
    detail=a.output.open('w') if a.output else None
    if detail:print('source_id q0_degree q1_degree q2_degree q3_degree masks_1_through_15 six_pair_memberships',file=detail)
    for line in (HERE/'catalog-201.tsv').read_text().splitlines():
        id0,w=line.split();g=decoded(w);dim=dimensions(g);q=[v for v in range(19) if len(g[v])>=10]
        for ds in combinations_with_replacement(range(19,24),4):
            if sum(ds)!=a.sum:continue
            for D in sorted(set(permutations(ds))):
                traces=set()
                for m in MATCH:traces.update(all_counts(dim,D,m))
                for rows in sorted(traces):
                    digest['traces']+=1;allowed=[accepts(folder,*signature(g,q,p,rows)) for p in PAIRS];digest[sum(allowed)]+=1
                    if detail:print(id0,*D,','.join(map(str,rows[1:])),''.join('1'if a else '0'for a in allowed),file=detail)
                    if a.sum==85:
                        links=[sum(signature(g,q,p,rows)[1])+2 for p in PAIRS]
                        outside_single=sum(rows[1<<i] for i in range(4))
                        inside_single=sum(sum(v in g[x] for x in q)==1 for v in range(19) if v not in q)
                        thirteen=[set(p) for p,c in zip(PAIRS,links) if c==13]
                        assert sorted(links)==[9,9,9,9,13,13] and not thirteen[0]&thirteen[1] and inside_single+outside_single==11
                        assert sum(allowed)==5
    if detail:detail.close()
    print(dict(digest),flush=True)
if __name__=='__main__':main()
