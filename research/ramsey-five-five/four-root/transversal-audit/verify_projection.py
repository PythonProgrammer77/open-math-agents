"""Independent catalog, cover-score and unrestricted five-set branching audit."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from math import lcm
import argparse,json

PAIRS=list(combinations(range(4),2))


def decode(raw):
    n=raw[0]-63;g=[0]*n
    for i in range(n):
        for j in range(i):
            k=i*(i-1)//2+j
            if (raw[1+k//6]-63)&(32>>(k%6)):g[j]|=1<<i;g[i]|=1<<j
    return g


def orbit_classes(a,b):
    n=a*b;unused=set(range(1<<n));classes={}
    generators=[]
    for h in range(a-1):
        generators.append([((i+1 if i==h else i-1 if i==h+1 else i)*b+j) for i in range(a) for j in range(b)])
    for h in range(b-1):
        generators.append([(i*b+(j+1 if j==h else j-1 if j==h+1 else j)) for i in range(a) for j in range(b)])
    while unused:
        start=min(unused);opened=[start];members=set(opened)
        for m in opened:
            for p in generators:
                nxt=sum(1<<p[i] for i in range(n) if m>>i&1)
                if nxt not in members:members.add(nxt);opened.append(nxt)
        for m in members:classes[m]=start
        unused-=members
    return classes


def order_matching(a,b,m):
    red=[(i,j) for i in range(a) for j in range(b) if m>>(i*b+j)&1]
    for k in reversed(range(a+1)):
        if any(len({i for i,j in es})==k and len({j for i,j in es})==k for es in combinations(red,k)):return k
    assert False


def reconstruct(catalog):
    classes={(a,b):orbit_classes(a,b) for b in range(4) for a in range(b+1)}
    representatives=defaultdict(lambda:defaultdict(set));D=1
    for n in range(2,14):
        src=[b'A?',b'A_'] if n==2 else (catalog/f'r35_{n}.g6').read_bytes().splitlines()
        for word in src:
            adj=decode(word);h=sum(x.bit_count() for x in adj)//2
            if not h:continue
            D=lcm(D,h)
            for left in range(n):
                for right in range(n):
                    if not (adj[left]>>right&1):continue
                    p=[i for i in range(n) if i!=right and adj[left]>>i&1]
                    q=[i for i in range(n) if i!=left and adj[right]>>i&1]
                    a,b=len(p),len(q)
                    if a>b:continue
                    word=sum(((adj[i]>>j)&1)<<(k*b+ell) for k,i in enumerate(p) for ell,j in enumerate(q))
                    representatives[n,a,b][classes[a,b][word]].add(h)
    allowed={};cap=defaultdict(list);matrix_edges={}
    for key,patterns in representatives.items():
        n,a,b=key;options={}
        for mask,rep in classes[a,b].items():
            hs=patterns.get(rep)
            if not hs:continue
            options[mask]=max((2*n-19)*(D//h) for h in hs)
            if mask==rep:
                nu=order_matching(a,b,mask)
                for h in hs:cap[n,a,b,h].append(nu)
        allowed[key]=options
        matrix_edges[key]={m:patterns[classes[a,b][m]] for m in options}
    return D,allowed,cap,matrix_edges


@lru_cache(None)
def counts_tuple(s):
    # All intersection-count patterns, including dominated patterns.
    opts=[[i for i in range(16) if i.bit_count()==m] for m in s]
    return tuple({tuple((x[i]&x[j]).bit_count() for i,j in PAIRS) for x in product(*opts)})


@lru_cache(None)
def constraints(s):
    # A blue five requires its red hitting edge to connect distinct parts.
    ids=[(i,j) for i,u in enumerate(s) for j in range(u)]
    def pairs(subset):
        literals=[]
        for (p,a),(q,b) in combinations(subset,2):
            if p!=q:literals.append((PAIRS.index((p,q)),1<<(a*s[q]+b)))
        return tuple(literals)
    return tuple(pairs(z) for z in combinations(ids,5))


def unrestricted(s,profiles,goal):
    # For any required red mask choose the single best-scoring catalog matrix
    # above it. A remaining blue five forces one of its crossing edges red.
    witnesses=constraints(s)
    failed=set();nodes=0
    def extend(required):
        nonlocal nodes
        if required in failed:return False
        nodes+=1;selected=[p[m] for p,m in zip(profiles,required)]
        upper=sum(x[0] for x in selected)
        if upper<goal:failed.add(required);return False
        material=[x[1] for x in selected];options=None
        for incident in witnesses:
            if any(material[j]&bit for j,bit in incident):continue
            choices=[]
            for j,bit in incident:
                nxt=required[j]|bit
                potential=upper-selected[j][0]+profiles[j][nxt][0]
                if potential>=goal:choices.append((j,nxt))
            if options is None or len(choices)<len(options):options=choices
            if not options:break
        if options is None:return True
        for i,m in options:
            candidate=required[:i]+(m,)+required[i+1:]
            if extend(candidate):return True
        failed.add(required);return False
    outcome=extend((0,)*6)
    return outcome,nodes


def main():
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('frames',type=Path)
    p.add_argument('capacities',type=Path);p.add_argument('exact',type=Path);a=p.parse_args()
    scale,W,caps,_=reconstruct(a.catalog)
    stated={}
    for x in a.capacities.read_text().splitlines()[1:]:
        n,i,j,h,l,u=map(int,x.split());stated[n,i,j,h]=l,u
    assert {k:(min(v),max(v)) for k,v in caps.items()}==stated
    print('independent normalized matrix orbits agree on all',len(caps),'h-specific role capacities')
    doc=json.loads(a.exact.read_text());assert doc['scale']==scale
    numerator,denominator=doc['cut'];goal=(numerator*scale+denominator-1)//denominator
    certified={r['id']:r for r in doc['rows']}
    crossing={};costs={}
    for key,opt in W.items():
        _,u,v=key
        caps={m:order_matching(u,v,m) for m in opt}
        costs[key]=[max((w for m,w in opt.items() if caps[m]>=need),default=-10**16) for need in range(4)]
        crossing[key]=[
            max(((w,m.bit_count(),m) for m,w in opt.items() if (m&z)==z),default=(-10**16,0,0))[::2]
            for z in range(1<<(u*v))]
    matches=0;exceptional=0;excluded=0;nodes=0;score_loss=0
    for idx,line in enumerate(a.frames.read_text().splitlines(),1):
        frame=tuple(map(int,line.split()));s=tuple(x-1 for x in frame[:4]);c=frame[4:]
        keys=[(c[5-k],s[i],s[j]) for k,(i,j) in enumerate(PAIRS)]
        vals=[costs[key] for key in keys];raw=sum(x[0] for x in vals)
        assert raw*denominator>=numerator*scale
        best=max(sum(col[h] for col,h in zip(vals,req)) for req in counts_tuple(s))
        score_loss+=best<raw
        if best>=goal:
            matches+=1;assert idx not in certified
            continue
        exceptional+=1;row=certified[idx];assert row['t']+row['c']==list(frame)
        feasible,work=unrestricted(s,[crossing[k] for k in keys],goal);nodes+=work
        assert feasible==(row['result']=='SAT'),(idx,row,feasible)
        excluded+=not feasible
        print('frame',idx,'directly checked',work,'required-red states','SAT' if feasible else 'UNSAT',flush=True)
    assert exceptional==len(certified)
    print('all cover optima independently reconstructed; frames with any cover loss',score_loss)
    print('cover score met',matches,'below',exceptional,'exact unrestricted exclusions',excluded,'direct five-set branching states',nodes)

if __name__=='__main__':main()
