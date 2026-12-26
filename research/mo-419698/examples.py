"""Exact counts via binary row reduction. The last two ranks eliminated
are consecutive middle levels of a Boolean lattice, not descent positions.
"""
from functools import cache
from itertools import permutations
from math import comb, factorial

@cache
def eliminate(k):
    N=1<<k
    if k<3:
        return (1 if k==1 else 2),1
    r=(k-1)//2
    X=[x for x in range(N) if x.bit_count()==r]
    Y=[y for y in range(N) if y.bit_count()==r+1]
    n=len(Y)
    containing={i:sum(1<<j for j,y in enumerate(Y) if y&i==i)
                for i in range(N)}
    supersets=[sum(1<<j for j in range(N) if j&i==i) for i in range(N)]
    subsets=[sum(1<<j for j in range(N) if j&i==j) for i in range(N)]
    full=(1<<N)-1

    def outer(order,cones):
        # Enumerate supports of odd path counts, accumulating multiplicities.
        def go(i,mask,parity,weight):
            if i==len(order):
                yield mask,parity,weight
                return
            v=order[i]
            if (parity>>v)&1:
                yield from go(i+1,mask,parity,weight)
                yield from go(i+1,mask|(1<<v),parity^cones[v],weight)
            else:
                yield from go(i+1,mask,parity,2*weight)
        return go(0,0,full,1)

    def pairs():
        if k>6:
            lo=[v for v in range(1,N-1) if v.bit_count()<r]
            hi=[v for v in reversed(range(1,N-1)) if v.bit_count()>r+1]
            for l,p,u in outer(lo,supersets):
                for _,q,v in outer(hi,subsets):
                    yield l|1,p,q,u*v
            return
        # Through six bits the outside levels comprise singletons,
        # co-singletons, and (for six only) co-pairs. Relabel the ground
        # set to canonicalize the first two masks jointly.
        vertices=[1<<j for j in range(k)]
        for m in range(k+1 if k>=4 else 1):
            q=full
            for i in vertices[:m]:
                q^=subsets[N-1-i]
            edges=[i for i in range(N) if i.bit_count()==4] if k==6 else []
            eligible=[i for i in edges if q>>i&1]
            for a in range(m+1 if r>1 else 1):
                for b in range(k-m+1 if r>1 else 1):
                    p=full
                    l=1
                    for v in vertices[:a]+vertices[m:m+b]:
                        l|=1<<v
                        p^=supersets[v]
                    weight=comb(k,m)*comb(m,a)*comb(k-m,b) << (len(edges)-len(eligible))
                    w=q
                    yield l,p,w,weight
                    # Gray code toggles one available co-pair at a time.
                    for step in range(1,1<<len(eligible)):
                        w^=subsets[eligible[(step&-step).bit_length()-1]]
                        yield l,p,w,weight

    total=cases=mass=0
    last=None
    for l,p,q,weight in pairs():
        cases+=1
        mass+=weight
        if p!=last:
            low=[(i,containing[i]) for i in X if p>>i&1]
            py=sum(1<<j for j,y in enumerate(Y) if p>>y&1)
            last=p
        qy=sum(1<<j for j,y in enumerate(Y) if q>>y&1)
        # Bit 0 is the affine constant. Bits 1..n are variables y.
        basis={}
        for i,incidence in low:
            row=((incidence&qy)<<1)|((q>>i)&1)
            while row>1 and row.bit_length() in basis:
                row^=basis[row.bit_length()]
            if row==1:
                break
            if row:
                basis[row.bit_length()]=row
        else:
            phase=((py&qy)<<1)|((q&l).bit_count()&1)
            while phase>1 and phase.bit_length() in basis:
                phase^=basis[phase.bit_length()]
            if phase<=1:
                total+=(1-2*phase)*weight*(1<<(len(X)+n-len(basis)))
    assert mass==1<<(N-2-len(X)-n)
    return ((1<<(N-2))-total)//2,cases

def f(n):
    assert n>0
    k=n.bit_count()
    return eliminate(k)[0] << (n+1-(1<<k))

if __name__=='__main__':
    for n in range(1,10):
        odd=set()
        for p in permutations(range(n)):
            desc=sum(1<<j for j in range(n-1) if p[j]>p[j+1])
            odd.symmetric_difference_update([desc])
        assert len(odd)==f(n)
    for k in range(1,7):
        n=2**k-1
        print(n,f(n),"outer cases",eliminate(k)[1],flush=True)
    assert f(15)==7424
    assert f(63)==2**36*11*1031*2939
