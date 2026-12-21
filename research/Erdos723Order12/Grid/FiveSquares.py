"""Independent common-transversal search for the two five-square sets in Bose--Chakravarti--Knuth."""
from itertools import combinations,product
from collections import Counter


def mapping(s):
    return tuple(6*int(a)+int(b) for a,b in s.split())


SETS=[
    [tuple(range(12)), mapping('00 02 01 14 13 15 03 05 04 11 10 12'),
     mapping('00 14 04 12 02 10 13 01 11 05 15 03'),mapping('00 05 13 02 14 11 12 04 15 01 03 10'),
     mapping('00 10 05 11 15 04 02 12 14 03 01 13')],
    [tuple(range(12)), mapping('00 02 01 11 10 12 13 15 14 04 03 05'),
     mapping('00 11 04 15 02 13 03 14 01 12 05 10'),mapping('00 12 03 02 14 11 05 04 15 01 10 13'),
     mapping('00 13 15 01 05 14 12 02 11 10 04 03')]]


def add(a,b):
    return 6*((a//6)^(b//6))+(a%6+b%6)%6


def transversals(maps,collect=False):
    # Normalize the column of row zero to zero by simultaneous translation.
    # In each other row choose one column, allowing each column and each symbol at most once.
    table=[[sum(1<<(12*k+z) for k,z in enumerate([c]+[add(f[r],c) for f in maps]))
            for c in range(12)] for r in range(12)]
    nodes=0
    path=[0]*12;found=[]
    def pick(rest,occupied):
        nonlocal nodes
        nodes+=1
        if not rest:
            if collect:found.append(tuple(path))
            return 1
        viable=[(sum(1 for v in table[r] if not v&occupied),r) for r in rest]
        _,r=min(viable)
        new=rest-{r}
        total=0
        for c,v in enumerate(table[r]):
            if v&occupied:continue
            path[r]=c;total+=pick(new,v|occupied)
        return total
    count=pick(set(range(1,12)),table[0][0])
    return (found,nodes) if collect else (count,nodes)


def residual(maps,full=False):
    """Translation orbits of uncovered unordered point pairs; the two row indices orient a pair."""
    candidates,_=transversals(maps,True)
    inv=lambda t:6*(t//6)+(-t)%6
    delta=lambda a,b:add(b,inv(a))
    cols=[];defects=[]
    for i,j in combinations(range(12),2):
        # A single symbol line satisfies f(i)+c_i=f(j)+c_j.
        used={0}|{delta(f[j],f[i]) for f in maps}
        assert len(used)==len(maps)+1
        for d in set(range(12))-used:
            ids=[k for k,h in enumerate(candidates) if delta(h[i],h[j])==d]
            if not ids:defects.append((i,j,d))
            cols.append(ids)
    if full:return candidates,cols,defects
    return len(candidates),len(defects)


if __name__=='__main__':
    for case,rows in enumerate(SETS,1):
        mats=[[[add(f[r],c) for c in range(12)] for r in range(12)] for f in rows]
        for M in mats:assert all(set(line)==set(range(12)) for line in M+list(zip(*M)))
        for A,B in combinations(mats,2):assert len({(A[r][c],B[r][c]) for r,c in product(range(12),repeat=2)})==144
        for size in (2,3,4,5):
            out=[transversals(s) for s in combinations(rows,size)]
            print(case,size,'normalized transversal counts',dict(sorted(Counter(x for x,n in out).items())), 'nodes',sum(n for x,n in out))
        print('two-square holes',[(i,j,*residual([rows[i],rows[j]])) for i,j in combinations(range(5),2)])
