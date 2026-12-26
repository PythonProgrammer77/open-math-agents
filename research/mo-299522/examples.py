"""Construct a labeled graph with specified triangle counts by interval search.

Call solve(m, targets) for m edges and one count per vertex. The result is a
tuple of pairs i < j with zero-based labels, or None on infeasibility.
"""
from itertools import combinations, product
from math import comb


def solve(m, targets):
    t = tuple(targets)
    n = len(t)
    if not all(isinstance(x, int) for x in (m, *t)):
        raise TypeError("integer edge and triangle counts required")
    size = comb(n, 2)
    if m < 0 or m > size or sum(t) % 3 or any(x < 0 for x in t):
        return None
    # The ordering affects only which solution we find first.
    edges = sorted(combinations(range(n), 2),
                   key=lambda e: -sum(t[i] for i in e))
    low = [0]*n
    high = [(1 << n)-1-(1 << i) for i in range(n)]
    lower = [0]*n
    upper = [comb(max(n-1, 0), 2)]*n

    def adjust(rows, counts, i, j, delta):
        # Toggle edge ij. Its common neighbors are the same before and after.
        mask = rows[i] & rows[j]
        counts[i] += delta*mask.bit_count()
        counts[j] += delta*mask.bit_count()
        while mask:
            bit = mask & -mask
            counts[bit.bit_length()-1] += delta
            mask -= bit
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i

    # Tasks include the rollback operations for a depth-first traversal.
    # In a visit(k, a), k edges have been decided and a are mandatory.
    tasks = [('visit', 0, 0)]
    while tasks:
        action, k, a = tasks.pop()
        if action == 'exclude':
            i, j = edges[k]
            adjust(low, lower, i, j, -1)
            adjust(high, upper, i, j, -1)
            tasks.append(('restore', k, a))
            tasks.append(('visit', k+1, a))
        elif action == 'restore':
            adjust(high, upper, *edges[k], 1)
        else:
            b = a + size-k
            if not (a <= m <= b and all(lower[i] <= t[i] <= upper[i] for i in range(n))):
                continue
            if m == a or m == b:
                rows, counts = (low, lower) if m == a else (high, upper)
                if tuple(counts) == t:
                    return tuple((i, j) for i, j in edges if rows[i] >> j & 1)
                continue
            adjust(low, lower, *edges[k], 1)
            tasks.append(('exclude', k, a))
            tasks.append(('visit', k+1, a+1))
    return None


def signature(n, edges):
    # Independent check via unordered triples, without bit masks.
    E = set(edges)
    assert len(E) == len(edges) and all(0 <= i < j < n for i, j in E)
    t = [0]*n
    for i, j, k in combinations(range(n), 3):
        if (i, j) in E and (j, k) in E and (i, k) in E:
            for v in (i, j, k):
                t[v] += 1
    return len(edges), tuple(t)


def verify():
    total = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        possible = {signature(n, E) for k in range(len(pairs)+1)
                    for E in combinations(pairs, k)}
        cases = possible
        if n <= 4:
            values = range(comb(max(n-1, 0), 2)+1)
            cases = set(product(range(len(pairs)+1), product(values, repeat=n)))
        for m, t in cases:
            answer = solve(m, t)
            if answer is None:
                assert (m, t) not in possible, (n, m, t)
            else:
                assert signature(n, answer) == (m, t), (n, m, t, answer)
        print(f"n={n}: {len(possible)} feasible signatures, {len(cases)} tested")
        total += len(cases)
    print(f"Passed {total} input cases")


if __name__ == '__main__':
    print(solve(5, [2, 2, 1, 1]))
    print(solve(3, [1, 0, 0, 0]))
    verify()
