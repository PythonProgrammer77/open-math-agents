"""Check the two incidence budgets for holes and replay the rooted pencil test."""
from itertools import combinations, permutations, product
from collections import Counter


def pairs(n):
    return n*(n-1)//2


def balanced(k,d,shift):
    q,r=divmod(d,k)
    return (k-r)*pairs(q-shift)+r*pairs(q+1-shift)


def bounds():
    indices=range(3)
    links=list(combinations(indices,2))
    limits={}
    for m in range(4):
        shared=links[:m]
        private=[5-sum(j in ij for ij in shared) for j in indices]
        values=[]
        for z0 in range(min(private[i]*private[j] for i,j in links)+1):
            for ts in product(*(range(1,private[3-i-j]+1) for i,j in shared)):
                z=z0+sum(ts)
                degrees=[z0+sum(t for ij,t in zip(shared,ts) if i not in ij) for i in indices]
                def bill(s):
                    return sum(pairs(t-s) for t in ts)+sum(balanced(k,d,s) for k,d in zip(private,degrees))
                values.append(min((pairs(z)-bill(0))//10,
                                  (pairs(z)-13*z+157-(21+m)-bill(1))//6))
        limits[m]=max(values)
    limits['concurrent positive']=max(
        min((pairs(z+t)-pairs(t)-3*balanced(4,z,0))//10,
            (pairs(z+t)-13*(z+t)+157-24-pairs(t-1)-3*balanced(4,z,1))//6)
        for t in range(1,7) for z in range(17))
    assert set(limits.values())=={5}
    return limits


EDGES=tuple(combinations(range(3),2))
RAYS=[(4,0)]*5+[(2,1)]*3+[(1,0)]*5


def rooted_types():
    candidates=[(p,p,p) for p in range(13) if p not in (5,6,7)]
    candidates.extend(loc for loc in permutations(range(13),3)
                      if all(p not in (5+i,5+j) for (i,j),p in zip(EDGES,loc)))
    reps={}
    for loc in candidates:
        signatures=[]
        for perm in permutations(range(3)):
            sig=[]
            for i,j in EDGES:
                p=loc[EDGES.index(tuple(sorted((perm[i],perm[j]))))]
                sig.append(('A',0) if p<5 else ('C',0) if p>=8 else ('B',perm.index(p-5)))
            signatures.append(tuple(sig))
        reps[min(signatures),len(set(loc))]=loc
    assert len(reps)==12
    return reps.values()


def ray_cells(loc):
    rows=[]
    for ray,(plus,minus) in enumerate(RAYS):
        groups=[{i} for i in range(3)]
        for (i,j),r in zip(EDGES,loc):
            if ray!=r:
                continue
            a=next(g for g in groups if i in g)
            b=next(g for g in groups if j in g)
            if a!=b:
                a.update(b);groups.remove(b)
        hist=[12-plus-minus,plus,minus]
        hits=[]
        for group in groups:
            colors={1 if ray<5 else 2 if ray==i+5 else 0 for i in group}
            assert len(colors)==1
            c=colors.pop()
            hist[c]-=1
            hits.append((c,group))
        assert min(hist)>=0
        rows.append((hist,hits))
    return rows


def minimum_rooted(loc):
    rows=ray_cells(loc)
    best=157
    for coeff in product(range(3),repeat=3):
        limits=11-sum(bool(c) for c in coeff)
        dp={(0,0):0}
        for hist,hits in rows:
            h=hist[:]
            for color,group in hits:
                h[(color+sum(coeff[i] for i in group))%3]+=1
            assert sum(h)==12
            nxt={}
            for (res,used),w in dp.items():
                for b in range(3):
                    index=((res+b)%3,used+bool(b))
                    if index[1]<=limits:
                        nxt[index]=min(nxt.get(index,157),w+12-h[-b%3])
            dp=nxt
        for (center,_),w in dp.items():
            if center and (1+sum(coeff)+center)%3:
                best=min(best,w+1)
    return best


if __name__=='__main__':
    print('Maximum number of holes under the two budgets:',bounds())
    rooted=Counter(minimum_rooted(case) for case in rooted_types())
    assert rooted=={43:12}
    print('Minimum weight for a shift hitting the marked point, on the sixteen specified lines:',dict(rooted))
