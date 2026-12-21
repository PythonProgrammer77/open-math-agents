"""Trial division and exhaustive enumeration of possible totient preimages."""
from math import isqrt, prod

def factor(n):
    result = {}
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            result[d] = e
    if n > 1:
        result[n] = 1
    return result

def phi(n):
    return prod((p - 1) * p**(e - 1) for p, e in factor(n).items())

def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p**a for a in range(e + 1) for d in ds]
    return sorted(ds)

def preimages(w):
    possible = [d+1 for d in divisors(w) if factor(d+1) == {d+1: 1}]
    current = [(1, 1)]
    for p in possible:
        options = [(1, 1)]
        x, val = p, p-1
        while w % val == 0:
            options.append((x, val))
            x, val = x*p, val*p
        current = [(m*x, u*v) for m, u in current for x, v in options if w % (u*v) == 0]
    return possible, [m for m, u in current if u == w]

if __name__ == "__main__":
    assert preimages(4)[1] and sorted(preimages(4)[1]) == [5, 8, 10, 12]
    for k, m in [(23, 23), (11, 1837)]:
        w = phi(k*k) * phi(m)
        possible, roots = preimages(w)
        assert factor(w-1) == {w-1: 1} and not roots
        print(k*k + m, k, m, w-1, factor(w), possible, roots)
