"""All integral autocorrelation factors. Requires SymPy 1.14."""
from itertools import product
from math import isqrt, prod
from collections import defaultdict
from sympy import Poly, ZZ, symbols
x = symbols('x')


def correlations(c):
    return tuple(sum(v*w for v,w in zip(c,c[j:])) for j in range(len(c)))


def reciprocal(f):
    r = Poly.from_list(f.all_coeffs()[::-1],x,domain=ZZ)
    return r if r.LC() > 0 else -r


def solve(a):
    """Yield each integer vector, including both signs and all shifts."""
    if not any(a):
        yield (0,)*len(a)
        return
    if a[0] <= 0:
        return
    d = max(i for i,c in enumerate(a) if c)
    F = Poly.from_list(list(a[1:d+1])[::-1]+list(a[:d+1]), x, domain=ZZ)
    content, factors = F.factor_list()
    m = abs(int(content))
    if isqrt(m)**2 != m:
        return
    base = Poly(isqrt(m),x,domain=ZZ)
    pending = dict(factors)
    pairs = []
    while pending:
        f,e = pending.popitem()
        g = reciprocal(f)
        if g == f:
            if e%2:
                return
            base *= f**(e//2)
        else:
            assert pending.pop(g) == e
            pairs.append((f,g,e))
    for split in product(*(range(e+1) for _,_,e in pairs)):
        P = prod((f**j*g**(e-j) for (f,g,e),j in zip(pairs,split)), start=base)
        coeffs = tuple(int(t) for t in reversed(P.all_coeffs()))
        for sign in (1,-1):
            for shift in range(len(a)-d):
                c = (0,)*shift+tuple(sign*t for t in coeffs)+(0,)*(len(a)-1-d-shift)
                assert correlations(c) == tuple(a)
                yield c


if __name__ == '__main__':
    total = 0
    for n in range(3):
        truth = defaultdict(set)
        for c in product(range(-2,3),repeat=n+1):
            a = correlations(c)
            if a[0]<=8:
                truth[a].add(c)
        for a0 in range(-1,9):
            for tail in product(range(-8,9),repeat=n):
                a = (a0,)+tail
                actual = list(solve(a))
                assert len(actual)==len(truth[a]) and set(actual)==truth[a]
                total += 1
    print(total, "inputs compared to exhaustive coefficient search.")
    for a in [(3,1),(5,2),(5,2,0),(33,20,4),(2,-1)]:
        print(a,list(solve(a)))
