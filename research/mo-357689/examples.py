"""Exact minimum-degree interpolation over Q. No third-party packages."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod, perm

def moment(pair, b):
    a, p = pair
    if any(k < h for k, h in zip(b, a)):
        return Q(0)
    return prod(perm(k, h)*Q(t)**(k-h) for k, h, t in zip(b, a, p))

def add(f, r, g):
    for a, v in g.items():
        f[a] = f.get(a, 0) + r*v
        if not f[a]:
            del f[a]

def shift(a, j):
    return a[:j]+(a[j]+1,)+a[j+1:]

def numerator(pairs, i):
    a, _ = pairs[i]
    f = {a: Q(prod(map(factorial, a)))}
    for l, (order, pt) in enumerate(pairs):
        if l != i:
            for j, (h, t) in enumerate(zip(order, pt)):
                if t:
                    for _ in range(h+1):
                        add(f, -Q(t), {shift(b,j): v for b, v in f.items()})
    return f

def solve(pairs, values):
    """Pairs are distinct tuples (multi-index, point). Return (d, sparse P)."""
    m = len(pairs)
    assert m == len(values) and len(set(pairs)) == m
    if not m:
        return 0, {}
    n = len(pairs[0][0])
    assert all(len(a)==len(p)==n and min(a,default=0)>=0 for a,p in pairs)
    f = [numerator(pairs, i) for i in range(m)]
    E = [[Q(i==j) for j in range(m)] for i in range(m)]
    piv = []
    for i in range(m):
        b = min((b for g in f[i:] for b in g), key=lambda b:(sum(b),b))
        j = next(j for j in range(i,m) if b in f[j])
        for A in (f,E):
            A[i], A[j] = A[j], A[i]
        piv.append(b)
        for j in range(i+1,m):
            r = -f[j].get(b, Q(0))/f[i][b]
            add(f[j], r, f[i])
            E[j] = [v+r*u for v,u in zip(E[j],E[i])]
    # Back substitution uses the actual moments at the pivot monomials.
    P = {}
    for i in reversed(range(m)):
        def functional(b):
            return sum(t*moment(pair,b) for t,pair in zip(E[i],pairs))
        rhs = sum(a*b for a,b in zip(E[i],values))
        c = (rhs-sum(v*functional(b) for b,v in P.items()))/functional(piv[i])
        if c:
            P[piv[i]] = c
    return sum(piv[-1]), P

def check(pairs):
    m = len(pairs)
    for i in range(m):
        y = [int(j==i) for j in range(m)]
        d, P = solve(pairs,y)
        assert all(sum(b)<=d for b in P)
        assert [sum(v*moment(pair,b) for b,v in P.items()) for pair in pairs] == y
    # Independent scan of ordinary moments up to the first spanning degree.
    basis = {}
    for k in range(d+1):
        for b in product(range(k+1),repeat=len(pairs[0][0])):
            if sum(b)!=k:
                continue
            col = [moment(pair,b) for pair in pairs]
            for j in range(m):
                if col[j]:
                    if j not in basis:
                        basis[j]=[v/col[j] for v in col]
                        break
                    col=[u-col[j]*v for u,v in zip(col,basis[j])]
        if len(basis)==m:
            assert k==d
            return d
    raise AssertionError

if __name__ == "__main__":
    for t, expected in [(0,3),(2,2)]:
        assert check([((0,),(-1,)),((0,),(1,)),((1,),(t,))]) == expected
    count=0
    for pool in (list(product([(0,),(1,),(2,)], [(-1,),(0,),(1,),(2,)])),
                 list(product([(0,0),(0,1),(1,0)], [(0,0),(1,0),(0,1)]))):
        for r in range(1,5):
            for pairs in combinations(pool,r):
                check(pairs)
                count+=1
    print(count, "configurations passed")
