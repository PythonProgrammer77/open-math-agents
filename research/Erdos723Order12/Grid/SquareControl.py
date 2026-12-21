"""Count the four types of squares directly in small represented matroids."""
from collections import Counter,defaultdict
from itertools import combinations
from random import Random
from SquareFlags import test
from SquareCuts import squares


def rank(columns):
    basis={}
    for col in columns:
        w=list(col)
        for i in range(len(w)):
            z=w[i]
            if not z:continue
            if i not in basis:
                basis[i]=[z*a%3 for a in w];break
            w=[(x-z*y)%3 for x,y in zip(w,basis[i])]
    return len(basis)


def audit(C):
    n=len(C);R=rank(C)
    null={s:s.bit_count()-rank([x for j,x in enumerate(C) if s>>j&1]) for s in range(1<<n)}
    levels=[Counter() for _ in range(n+1)]
    edge=Counter();strata=defaultdict(Counter)
    for s,t in null.items():
        j=s.bit_count();levels[j][t]+=1
        out=[1<<i for i in range(n) if not s>>i&1]
        edge[j,t]+=sum(null[s|a]>t for a in out)
        for a,b in combinations(out,2):
            m=null[s|a]+null[s|b]-2*t;d=null[s|a|b]-t
            key={(2,2):'LL',(1,1):'LN',(0,1):'PP',(0,0):'II'}[m,d]
            strata[j,t][key]+=1
    for j in range(n-1):
        for t in range(n-R+1):
            v=strata[j,t];a,b,c,d=[v[k] for k in ('LL','LN','PP','II')]
            assert 2*a+b==(n-j-1)*edge[j,t]
            assert b+2*c+2*d==(n-j-1)*((n-j)*levels[j][t]-edge[j,t])
            assert 2*strata[j,t-1]['LL']+b+2*c==(j+1)*edge[j+1,t]
    assert not test(levels,R)[1]
    assert not squares(levels,R)


if __name__=='__main__':
    rng=Random(723)
    for dim in range(1,7):
        for k in range(3):
            cols=[tuple(rng.randrange(3) for _ in range(dim)) for _ in range(9)]
            audit(cols)
    # All points of the projective plane of order three in their usual ternary representation.
    from itertools import product
    pg=[x for x in product(range(3),repeat=3) if any(x) and next(a for a in x if a)==1]
    audit(pg)
    print('Every labeled square agreed for 18 ternary matrices and PG(2,3).')
