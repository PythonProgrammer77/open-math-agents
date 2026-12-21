"""Auxiliary checks for the intercalate bound and its grid consequence.
Run with Python 3.10+ and assertions enabled. No third-party modules.
This verifies finite calculations, not the full mathematical argument.
"""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError('Enable assertions')
X=tuple(range(12))
def compose(a,b):
    return tuple(a[x] for x in b)
def inv(a):
    return tuple(a.index(i) for i in X)
def disjoint(a,b):
    return all(x!=y for x,y in zip(a,b))
def good(a,b):
    p=compose(inv(a),b)
    return disjoint(a,b) and compose(p,p)==X
def I(a,b):
    p=compose(inv(a),b)
    return sum(p[i]==j and p[j]==i for i,j in combinations(X,2))
def matchings(rest,perm):
    if not rest:
        yield tuple(perm)
        return
    u=rest[0]
    for v in rest[1:]:
        perm[u]=v
        perm[v]=u
        yield from matchings(tuple(x for x in rest if x!=u and x!=v),perm)

# Common neighbor normalized to identity. Normalize one additional row by
# conjugating its perfect matching to xor 1. Check every possible other row.
M=list(matchings(X,list(X)))
assert len(M)==10395
A=tuple(x^1 for x in X)
B=tuple(x^2 for x in X)
pairs=Counter(I(A,p) for p in M if disjoint(A,p))
assert set(pairs)=={0,2,6}
print('Common neighbor, intercalates per pair:',dict(pairs))
# A normalized perfect triangle splits into three regular Klein orbits.
cand=[p for p in M if good(p,A) and good(p,B)]
assert all(I(p,q)==0 for p,q in combinations(cand,2) if disjoint(p,q))
print('Common triangle, eligible fourth rows:',len(cand))

@lru_cache(None)
def deficit(n,r):
    if n<=1: return 0
    # For each possible maximum clique size k, minimize the guaranteed
    # crossing deficit per remaining vertex over its number h of neighbors.
    def cross(k):
        return min((k-h)*(6 if h==3 else 4 if h else 2) for h in range(k))
    return min((n-k)*cross(k)+deficit(n-k,k) for k in range(1,min(n,r)+1))
assert deficit(12,4)==72
print('Minimum certified deficit:',deficit(12,4))

# Explicit construction over F2^2 times F3.
def entry(r,c):
    a,x=divmod(r,3)
    b,y=divmod(c,3)
    sign_x=1 if a==0 or b==0 or a==b else -1
    sign_y=1 if a==0 else -1
    return 3*(a^b)+(sign_x*x+sign_y*y)%3
L=[tuple(entry(r,c) for c in X) for r in X]
assert all(sorted(v)==list(X) for v in L+list(zip(*L)))
direct=sum(L[r][i]==L[s][j] and L[r][j]==L[s][i]
           for r,s in combinations(X,2) for i,j in combinations(X,2))
assert direct==324==sum(I(a,b) for a,b in combinations(L,2))
print('Construction, direct intercalate count:',direct)
for row in L: print(' '.join(f'{x:2}' for x in row))
bound=66**2-11*direct
grids=157*78
assert bound==792 and grids*bound//3==3232944
total=grids*66**2//3
concurrent_cap=grids*(11*direct)//3
assert total==17781192 and concurrent_cap%7==1
nonconcurrent_min=total-7*(concurrent_cap//7)
assert nonconcurrent_min==3232945
assert 3*nonconcurrent_min>grids*66*12
print('Forced nonconcurrent four-line sets:',nonconcurrent_min)
print('A grid has a row pair with at least 13 nonconcurrent rectangles.')
