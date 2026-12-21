"""Check the labeled pencil quotient in known planes of odd prime order."""
from collections import Counter
from itertools import combinations,product
def rref(rows,p):
    basis={}
    for row in rows:
        x=row.copy()
        for j,b in sorted(basis.items()):
            a=x[j]
            if a:x=[(u-a*v)%p for u,v in zip(x,b)]
        h=next((i for i,v in enumerate(x) if v),None)
        if h is not None:
            z=pow(x[h],-1,p);basis[h]=[(z*v)%p for v in x]
    return list(basis.values())

def chart(p):
    rows=[(x,)+tuple((y-m*x)%p for m in range(p)) for x,y in product(range(p),repeat=2)]
    for i,j in combinations(range(p+1),2):
        assert len({(r[i],r[j]) for r in rows})==p*p
    def embed(s):
        u=[int(j==s)-int(j==0) for j in range(p)]
        return [(u[j]-u[0])%p for j in range(1,p-1)]
    rank=len(rref([sum((embed(t) for t in row),[]) for row in rows],p))
    assert rank*2==(p+1)*(p-2)
    if p>5:return rank,None
    # Characters given by the unquotiented differences of affine rows.
    ref=rows[0];checks=[]
    for row in rows[1:]:
        v=[int(s==row[i])-int(s==ref[i]) for i in range(p+1) for s in range(p)]
        checks.append(v)
    checks=rref(checks,p)
    def syndrome(row):
        return tuple((sum(v[i*p+t]-v[i*p+ref[i]] for i,t in enumerate(row)))%p for v in checks)
    h=Counter(syndrome(r) for r in product(range(p),repeat=p+1))
    assert all(syndrome(r)==syndrome(ref) for r in rows)
    assert h[syndrome(ref)]==p*p
    if p>=5:
        defects=set()
        for i in range(p+1):
            for a,b in product(range(p),repeat=2):
                if a==b:continue
                altered=[r[:i]+(b,)+r[i+1:] for r in rows if r[i]==a]
                assert len({syndrome(r) for r in altered})==1
                key=syndrome(altered[0]);assert key not in defects and h[key]>=p
                defects.add(key)
        assert len(defects)==(p+1)*p*(p-1)
    return rank,dict(sorted(Counter(h.values()).items()))
if __name__=='__main__':
    for p in (3,5,7,11,13):print(p,chart(p))
