"""Necessary tests for a ternary kernel three-space of support 30 in order 12.
Python 3 standard library. Run without -O. No existence of a plane is assumed
by the program. Use --export path.json to emit the surviving labeled inputs.
"""
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb
import json, sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
I = range(13)
V = [x for x in product(range(3),repeat=3) if any(x) and next(t for t in x if t)==1]
L = V + [tuple(-t % 3 for t in x) for x in V]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y)) % 3
def index(x):
    return L.index(x) % 13
D = [[dot(x,y) for y in V] for x in V]
def profiles():
    # Write ray weight as 18+3w, excluding 21. Sum of weights is 270.
    def rec(s,r):
        if len(s)==13:
            if r==0:
                yield tuple(s)
            return
        for a in (0,2,3,4):
            if a<=r:
                yield from rec(s+[a],r-a)
    out={}
    for w in rec([],12):
        # The four planes through a projective label count it four times
        # and every other label once.
        m=tuple(6-sum(w[j] for j in I if not row[j]) for row in D)
        if min(m)>=0:
            assert sum(m)==30
            out[w]=m
    return out

def changes():
    for a,b,c in product(V,L,L):
        if index(a)==index(b):
            continue
        if any(dot(a,h)==dot(b,h)==dot(c,h)==0 for h in V):
            continue
        yield tuple(index(tuple(dot(x,y) for y in (a,b,c))) for x in V)

def signings(w,m):
    # Each ray of weight 18 has nine points of each sign.
    rows=[tuple((0,1,-1)[D[k][j]] for j in I if w[j]==0) for k in I]
    ids=sorted((j for j in I if m[j]),key=lambda j:-m[j])
    pos=[0]*13
    def rec(i,s,left):
        if i==len(ids):
            yield tuple(pos)+tuple(a-b for a,b in zip(m,pos))
            return
        k=ids[i]
        row=rows[k]
        rest=[a-m[k]*abs(b) for a,b in zip(left,row)]
        for t in range(m[k]+1):
            v=[a+(2*t-m[k])*b for a,b in zip(s,row)]
            if all(abs(x)<=y for x,y in zip(v,rest)):
                pos[k]=t
                yield from rec(i+1,v,rest)
    yield from rec(0,[0]*w.count(0),[18]*w.count(0))

def blocks(w,n):
    # Nonempty intersection of a plane line with the support.
    # Vector sum zero. At most three hits in each weight-18 ray.
    active=[j for j in I if not w[j]]
    ids=[i for i in range(26) if n[i]]
    hits={i:tuple(int(bool(D[i%13][j])) for j in active) for i in ids}
    def rec(start,P,s,h):
        if len(P)>=2 and not any(s):
            yield P
        if len(P)==13:
            return
        for i in ids:
            if i<start or P.count(i)>=n[i]:
                continue
            t=tuple(a+b for a,b in zip(h,hits[i]))
            if max(t)<=3:
                yield from rec(i,P+(i,),tuple((a+b)%3 for a,b in zip(s,L[i])),t)
    return list(rec(0,(),(0,0,0),(0,)*len(active)))

def pencils(x,n,F):
    # Partition the other 29 labels into 13 lines through one fixed point.
    rem=list(n)
    rem[x]-=1
    opt={i:[] for i,t in enumerate(rem) if t}
    for b,P in enumerate(F):
        if x in P:
            q=Counter(P)
            q[x]-=1
            t=tuple((k,c) for k,c in q.items() if c)
            for i,_ in t:
                opt[i].append((b,t))
    def rec(d,low,taken):
        if not d:
            if not any(rem):
                yield tuple(sorted(taken))
            return
        if not any(rem):
            return
        cand=None
        for i in opt:
            if not rem[i]:
                continue
            A=[(b,t) for b,t in opt[i] if b>=low.get(i,0)
               and all(rem[k]>=c for k,c in t)]
            if not A:
                return
            if cand is None or len(A)<len(cand):
                cand,choice=A,i
        for b,t in cand:
            for k,c in t:
                rem[k]-=c
            yield from rec(d-1,{**low,choice:b},taken+(b,))
            for k,c in t:
                rem[k]+=c
    return sorted(set(rec(13,{},())))

def check(w,n):
    F=blocks(w,n)
    opts={}
    for i,c in enumerate(n):
        if c:
            opts[i]=pencils(i,n,F)
            if not opts[i]:
                return None
    # Lower bounds on multiplicity of each block from the pencils.
    B=[Counter(P) for P in F]
    lo=[max((n[x]*min(p.count(b) for p in opts[x])+r-1)//r
            for x,r in q.items()) for b,q in enumerate(B)]
    hi=[min(n[x]*max(p.count(b) for p in opts[x])//r
            for x,r in q.items()) for b,q in enumerate(B)]
    # Bound multiplicities using all pairs of labeled points.
    for x,y in combinations_with_replacement(opts,2):
        A=[q[x]*q[y] if x!=y else comb(q[x],2) for q in B]
        N=n[x]*n[y] if x!=y else comb(n[x],2)
        left=N-sum(a*v for a,v in zip(A,lo))
        if left<0:
            return None
        for i,a in enumerate(A):
            if a:
                hi[i]=min(hi[i],lo[i]+left//a)
    if any(a>b for a,b in zip(lo,hi)):
        return None
    # If a large block uses two or more copies of x, one must cover
    # all equal-label pairs of x while respecting block capacities.
    for j,Q in enumerate(B):
        if not hi[j] or len(F[j])<=4:
            continue
        for x in Q:
            if Q[x]<2:
                continue
            S={0}
            for i,q in enumerate(B):
                if q[x]>=2:
                    S={s+comb(q[x],2)*a for s in S for a in
                       range(max(lo[i],int(i==j)),hi[i]+1)}
            if comb(n[x],2) not in S:
                hi[j]=0
                break
    if any(a>b for a,b in zip(lo,hi)):
        return None
    live=[P for P,b in zip(F,hi) if b]
    assert max(map(len,live))<=4, (w,n,[P for P in live if len(P)>4])
    assert all((x+13)%26 not in P for P in live if len(P)>2 for x in P)
    assert sum(n[i]*n[13+i] for i in I)==27
    return dict(ray_weights=[18+3*a for a in w],multiplicities=n,patterns=live)

def search(o,limit=10000):
    n=o['multiplicities']
    pts=[i for i,m in enumerate(n) for _ in range(m)]
    group=[[j for j,x in enumerate(pts) if x==i] for i in range(26)]
    pairs=list(combinations(range(30),2))
    ix={p:i for i,p in enumerate(pairs)}
    B=[]
    for P in o['patterns']:
        for edges in product(*(combinations(group[i],r) for i,r in Counter(P).items())):
            B.append(tuple(sorted(sum(edges,()))))

    sets=[sum(1<<ix[p] for p in combinations(b,2)) for b in B]
    cand=[0]*len(pairs)
    for j,b in enumerate(B):
        for p in combinations(b,2):
            cand[ix[p]] |= 1<<j
    conflict=[0]*len(B)
    at=[[0]*30 for i in range(5)]
    for j,b in enumerate(B):
        for p in combinations(b,2): conflict[j]|=cand[ix[p]]
        for x in b: at[len(b)][x]|=1<<j
    remain=[[0]*30,[0]*30,[n[(x+13)%26] for x in pts],[10-2*n[(x+13)%26] for x in pts],[3+n[(x+13)%26] for x in pts]]
    nodes=0
    def dfs(need,avail,taken):
        nonlocal nodes
        nodes+=1
        if nodes>limit:raise TimeoutError
        if not need:return [B[j] for j in taken]
        m=need; cnt=999999; choices=0
        while m:
            v=m&-m;m-=v
            a=avail&cand[v.bit_length()-1]
            k=a.bit_count()
            if k<cnt:
                cnt=k;choices=a
                if cnt<=1:break
        while choices:
            v=choices&-choices;choices-=v
            j=v.bit_length()-1
            b=B[j];k=len(b)
            nxt=avail&~conflict[j]
            for x in b:
                remain[k][x]-=1
                if not remain[k][x]:nxt &= ~at[k][x]
            r=dfs(need^sets[j],nxt,taken+[j])
            if r:return r
            for x in b:remain[k][x]+=1
    try:
        ans=dfs((1<<len(pairs))-1,(1<<len(B))-1,[])
        assert ans
        return ans
    except TimeoutError: raise RuntimeError('Local construction budget exhausted')


def verify_local(o,B):
    # This is a linear space on the support only, with no exterior points.
    pts=[i for i,c in enumerate(o["multiplicities"]) for _ in range(c)]
    assert len(pts)==30 and len(B)==127
    assert Counter(map(len,B))=={2:27,3:64,4:36}
    assert Counter(x for b in B for x in b)==Counter({x:13 for x in range(30)})
    assert Counter(e for b in B for e in combinations(b,2))==Counter(combinations(range(30),2))
    for b in B:
        assert all(sum(L[pts[x]][j] for x in b)%3==0 for j in range(3))
    assert [sum(bool(dot(a,L[x])) for x in pts) for a in V]==o['ray_weights']
    disjoint=sum(set(a).isdisjoint(b) for a,b in combinations(B,2))
    assert disjoint==5661
    return pts

def main():
    data=profiles()
    G=set(changes())
    assert len(G)==5616
    seen=set()
    survivors=[]
    print('weights / orbit size / balanced signings / pass')
    for w in sorted(data):
        if w in seen:
            continue
        orbit={tuple(w[i] for i in p) for p in G}
        assert not (seen & orbit) and orbit<=data.keys()
        seen.update(orbit)
        signs=list(signings(w,data[w]))
        passed=[r for n in signs if (r:=check(w,n))]
        print(dict(Counter(sorted(18+3*a for a in w))),len(orbit),len(signs),len(passed))
        # Quotient only by global sign at this step.
        for r in passed:
            n=r['multiplicities']
            if n<=n[13:]+n[:13]:
                survivors.append(r)
    assert seen==data.keys()
    print('Profiles:',len(seen),'surviving inputs up to global sign:',len(survivors))
    print('All surviving inputs force 27 pairs, 64 triples and 36 quadruples.')
    assert len(survivors)==5
    for o in survivors:
        o['example_blocks']=search(o)
        o['point_labels']=verify_local(o,o['example_blocks'])
    print('Verified a local pair cover for each input. Exterior extension remains open.')
    if len(sys.argv)==3 and sys.argv[1]=='--export':
        with open(sys.argv[2],'w') as f:
            json.dump(dict(labels=L,instances=survivors),f,indent=2)
if __name__=='__main__':
    main()
