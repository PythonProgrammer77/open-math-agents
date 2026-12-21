"""Independent complete support-subset check on the existing plane PG(2,3)."""
from math import comb
from itertools import product,combinations
from collections import Counter
from FiberAudit import basis
from RankThree import R

plane=[[int(sum(a*b for a,b in zip(p,l))%3==0) for p in R] for l in R]
assert all(sum(row)==4 for row in plane)
def kraw(q,n,w,j):
    return sum((-1)**h*(q-1)**(j-h)*comb(w,h)*comb(n-w,j-h) for h in range(max(0,j-n+w),min(w,j)+1))
def run():
    n=13;rank=len(basis(plane));assert rank==7
    subsets=[[],[]];dest=[[0]*14 for _ in range(2)]
    for mask in range(1<<n):
        u=mask.bit_count();on=[i for i in range(n) if mask>>i&1];off=[i for i in range(n) if i not in on]
        a=u-len(basis([[r[i] for i in on] for r in plane]))
        b=rank-len(basis([[r[i] for i in off] for r in plane]))
        for j,k in enumerate([a,b]):subsets[j].append(27**k)
    for j,arr in enumerate(subsets):
        for bit in range(n):
            for mask in range(1<<n):
                if mask>>bit&1:arr[mask]-=arr[mask^(1<<bit)]
        assert min(arr)>=0
        for mask,v in enumerate(arr):dest[j][mask.bit_count()]+=v
    c,d=dest
    assert sum(c)==27**6 and sum(d)==27**7
    assert all(sum(n*kraw(27,13,w,i) for w,n in enumerate(c))==27**6*d[i] for i in range(14))
    # The nine points outside one line form a degree-three arc. Its four outside
    # points give the four parallel classes of the ordinary affine plane.
    arc={i for i,r in enumerate(plane[0]) if not r}
    blocks=[{i for i in arc if r[i]} for r in plane[1:]]
    cp=[[j for j,row in enumerate(plane[1:]) if row[x]] for x in set(range(13))-arc]
    assert len(arc)==9 and all(len(b)==3 for b in blocks)
    assert all(set.union(*(blocks[j] for j in cls))==arc and len(cls)==3 for cls in cp)
    assert all(sum(a in s and b in s for s in cp)==int(not blocks[a]&blocks[b]) for a,b in combinations(range(len(blocks)),2))
    print('PG(2,3): all 8192 shortening subsets, 14 genus-three transform rows and the entire degree-three-arc class cover verified.')
if __name__=='__main__':run()
