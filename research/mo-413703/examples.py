"""Independent exact checks for MO 413703. Only the Python standard library is needed."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import prod, factorial
from collections import defaultdict
from functools import lru_cache


def direct(n):
    # Expand the original signed factors, without assuming symmetry or parity.
    p = {(0,)*n: 1}
    for s in product((-1, 1), repeat=n-1):
        nxt = defaultdict(int)
        for mon, v in p.items():
            for i, sign in enumerate(s+(1,)):
                nxt[mon[:i]+(mon[i]+1,)+mon[i+1:]] += sign*v
        p = {u: v for u, v in nxt.items() if v}
    assert all(all(t%2 == 0 for t in u) for u in p)
    return {tuple(t//2 for t in u):v for u,v in p.items()}


def mul(p, r):
    out = defaultdict(int)
    for u, a in p.items():
        for v, b in r.items():
            out[tuple(i+j for i,j in zip(u,v))] += a*b
    return dict(out)


def rising(a, j):
    return prod(a+i for i in range(j))


def four(lam):
    M = sum(lam)
    b = F(1-M, 2)
    R = F(factorial(M)*rising(b,M),prod(factorial(t)*rising(b,t) for t in lam))
    if len(lam) <= 3:
        return R
    assert len(lam) == 4 and M%4 == 0
    a, q = b-1, M//4
    return R * sum(F((a+2*j)*rising(a,j)*rising(-q,j)*prod(rising(-t,j) for t in lam),
                     a*factorial(j)*rising(b+q,j)*prod(rising(b+t,j) for t in lam))
                   for j in range(min(lam)+1))


def general(lam, pivot):
    # Coefficient of exp(L) computed by the multivariate Euler identity.
    M = sum(lam)
    goal = lam[:pivot]+lam[pivot+1:]

    @lru_cache(None)
    def coefficient(beta):
        if not any(beta):
            return F(1)
        total = 0
        for u in product(*(range(v+1) for v in beta)):
            if not any(u):
                continue
            ratio = factorial(2*sum(u))//prod(factorial(2*t) for t in u)
            total -= M * ratio * coefficient(tuple(v-t for v,t in zip(beta,u)))
        return F(total, sum(beta))
    return coefficient(goal)


TABLE = {
    (8, 0, 0, 0, 0): 1,
    (7, 1, 0, 0, 0): -8,
    (6, 2, 0, 0, 0): 28,
    (5, 3, 0, 0, 0): -56,
    (4, 4, 0, 0, 0): 70,
    (6, 1, 1, 0, 0): 40,
    (5, 2, 1, 0, 0): -72,
    (4, 3, 1, 0, 0): 40,
    (4, 2, 2, 0, 0): 36,
    (3, 3, 2, 0, 0): 16,
    (5, 1, 1, 1, 0): -176,
    (4, 2, 1, 1, 0): 344,
    (3, 3, 1, 1, 0): -416,
    (3, 2, 2, 1, 0): -272,
    (2, 2, 2, 2, 0): 2008,
    (4, 1, 1, 1, 1): -752,
    (3, 2, 1, 1, 1): 928,
    (2, 2, 2, 1, 1): -1520,
}


def five(lam):
    # Multinomial expansion in the table, grouping identical partial sums.
    assert len(lam)==5 and sum(lam)%8==0
    terms = {u:TABLE[tuple(sorted(u, reverse=True))]
             for u in product(*(range(min(t,8)+1) for t in lam)) if sum(u)==8}
    p = {(0,)*5:1}
    for _ in range(sum(lam)//8):
        p = {u:v for u,v in mul(p,terms).items() if all(i<=t for i,t in zip(u,lam))}
    return p.get(lam,0)


def partitions(m,r):
    return [u[::-1] for u in combinations_with_replacement(range(m+1),r) if sum(u)==m]


if __name__=='__main__':
    for n in range(3,6):
        p = direct(n)
        cases = partitions(2**(n-2),n)
        for u in cases:
            v = p.get(u,0)
            for i in range(n):
                assert general(u,i)==v
            if n==5:
                assert TABLE[u]==v==five(u)
            if len([i for i in u if i])<=4:
                assert four(u[:4])==v
        assert all(p.get(tuple(sorted(u,reverse=True)),0)==v for u,v in p.items())
        print('n =',n,'checked',len(cases),'partitions, all anchors')
    p = direct(4)
    for q in [1,2,4,8]:
        if q>1:
            p = mul(p,p)
        cases = partitions(4*q,4)
        for u in cases:
            assert four(u)==p.get(u,0), (u, four(u),p.get(u,0))
        print('M =',4*q,'checked',len(cases),'partitions of length at most four')
    p = direct(5)
    square = mul(p,p)
    cases = [u for u in partitions(16,5) if all(u)]
    for u in cases:
        assert five(u)==square.get(u,0), u
    print('M = 16 checked',len(cases),'partitions of length five')
