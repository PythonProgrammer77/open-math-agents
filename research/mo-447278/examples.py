"""A deterministic balanced list of maximal chains. Standard Python 3."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, lcm


def chains(n):
    length = lcm(*(comb(n, k) for k in range(n+1)))
    current = [()] * length
    for k in range(1, n+1):
        targets = [s for s in combinations(range(n), k) for _ in range(length//comb(n,k))]
        options = {s:[j for j,t in enumerate(targets) if set(s).issubset(t)] for s in set(current)}
        match = {}

        def assign(i, seen):
            for j in options[current[i]]:
                if j not in seen:
                    seen.add(j)
                    if j not in match or assign(match[j], seen):
                        match[j] = i
                        return True
            return False

        for i in range(length):
            if not assign(i, set()):
                raise RuntimeError("no matching")
        for j,i in match.items():
            extra, = set(targets[j])-set(current[i])
            current[i] += (extra,)
        assert all(sorted(s) == list(t) for s,t in ((current[i],targets[j]) for j,i in match.items()))
    return current


def check(n, old, bernoulli):
    rows = chains(n)
    freq = Counter(frozenset(s[:k]) for s in rows for k in range(n+1))
    for k in range(n+1):
        for t in combinations(range(n),k):
            assert freq[frozenset(t)]*comb(n,k) == len(rows)
    actual = [0]*(n+1)
    for p in permutations(range(n)):
        desc = frozenset(i for i in range(n-1) if p[i]>p[i+1])
        actual[len(desc)] += freq[desc]
    eulerian = [1] if n == 0 else [
        (k+1)*(old[k] if k<n else 0)+(n-k)*(old[k-1] if k else 0)
        for k in range(n+1)]
    assert actual == [len(rows)//comb(n,k)*eulerian[k] for k in range(n+1)]
    value = Fraction(sum((-1)**k*a for k,a in enumerate(actual)),lcm(*range(1,n+2)))
    expected = Fraction(1) if n == 0 else -sum(
        Fraction((-1)**(n-k)*comb(n,k), n+1-k)*bernoulli[k] for k in range(n))
    assert value == expected
    print(n,len(rows),actual,value)
    bernoulli.append(value)
    return eulerian


if __name__ == "__main__":
    row, bs = [], []
    for n in range(9):
        row = check(n,row,bs)
