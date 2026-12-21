"""Deterministic certificate for the exact A233542 family in exact.md."""

from collections import Counter
from math import isqrt, prod

def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))

def trace(t, h, n):
    """Return V_h(t) modulo n, retaining adjacent values V_j and V_(j+1)."""
    x, y = 2, t
    for bit in bin(h)[2:]:
        middle = (x*y - t) % n
        if bit == '0':
            x, y = (x*x - 2) % n, middle
        else:
            x, y = middle, (y*y - 2) % n
    return x

def table():
    result = {}
    for u in range(1, 1972, 2):
        choices = tuple(r for r in range(1, 11) if prime((u << r) + 1))
        if len(choices) >= 3:
            result[u] = choices
    return result

def instance(rows, index, j, halve=False):
    """Return k,m,n from a mixed-radix index without enumerating the family."""
    D, total = 1, 0
    for u, choices in rows.items():
        index, which = divmod(index, len(choices))
        r = choices[which]
        total += r
        D *= (u << r) + 1
    assert index == 0 and 0 <= j <= (3081-total)//2
    k = 1 << j
    exponent = 3081 - total - max(2*j-1, 0)
    if halve:
        assert exponent == 1
        exponent = 0
    m = D << exponent
    return k, m, k*k+m

def verify():
    rows = table()
    assert len(rows) == 300 and max(rows) == 1971
    U = prod(rows)
    e, t = 3080, 221
    q = (U << e) - 1
    assert U.bit_length() == 2740 and q.bit_length() == 5820
    assert (2**e - 1)**2 > q > 1
    assert trace(t, (q+1)//4, q) == 0
    counts = Counter(map(len, rows.values()))
    ways = prod(map(len, rows.values()))
    assert sum(map(max, rows.values())) == 2539
    assert ways > 2**552 and ways*272 > 2**560
    assert sum(map(min, rows.values())) == 541
    Dmax = prod((u << min(rs)) + 1 for u,rs in rows.items())
    assert 2 * Dmax < 7 * (U << 541)
    assert 4 * 4**(2*1270-1) < q + 1
    distribution = Counter({0:1})
    for choices in rows.values():
        following = Counter()
        for b, count in distribution.items():
            for r in choices:
                following[b+r] += count
        distribution = following
    assert sum(distribution.values()) == ways
    even = sum(count*((3081-b)//2) for b, count in distribution.items())
    extra = sum(count for b, count in distribution.items() if b % 2 == 1)
    total = ways + even + extra
    assert total > 2**562
    for index in (0, ways//2, ways-1):
        for j in range(272):
            k, m, n = instance(rows, index, j)
            if j <= 135:
                assert n > 2**5551 and n & -n == k*k
            if j:
                assert q+1 < n*4**(j-1) < 4*(q+1)
        _, odd, _ = instance(rows, index, 0)
        s0 = (odd & -odd).bit_length()-1
        j = s0//2
        k, m, n = instance(rows, index, j)
        assert q+1 < n*4**(j-1) < 4*(q+1)
        if s0 % 2 == 0:
            k, m, n = instance(rows, index, j, halve=True)
            assert n%2 == 1 and q+1 < 2*n*4**(j-1) < 4*(q+1)
    print("choice multiplicities", sorted(counts.items()))
    print("trace residue", 0)
    print("prime bit length", q.bit_length())
    print("odd inputs", ways + extra)
    print("even inputs", even)
    print("all inputs", total)
    print("total leading bit", total.bit_length()-1)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    verify()
