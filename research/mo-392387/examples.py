"""Count multiset words up to relabeling by length. Pure Python.
Use the finite cutoff parameter for experiments. Full counts grow extremely fast.
"""
from itertools import product
from functools import cache
from math import factorial

@cache
def labeled(k, cap, minima, remaining):
    # minima generate the up-set of forbidden vectors.
    counts = [1]
    if remaining == 0:
        return tuple(counts)
    for v in product(range(cap+1), repeat=k):
        if any(le(w,v) for w in minima):
            continue
        new = tuple(sorted([v]+[w for w in minima if not le(v,w)]))
        next_limit = None if remaining is None else remaining-1
        for i,c in enumerate(labeled(k, cap+1, new, next_limit),1):
            if i == len(counts):
                counts.append(0)
            counts[i] += c
    return tuple(counts)

def le(u,v):
    return all(x<=y for x,y in zip(u,v))

def orbits(n, cutoff=None):
    cycles = [1]
    for r in range(n):
        cycles = [r*a+b for a,b in zip(cycles+[0],[0]+cycles)]
    counts = []
    for k,weight in enumerate(cycles):
        if weight:
            for i,c in enumerate(labeled(k,n+1,(),cutoff)):
                if i == len(counts):
                    counts.append(0)
                counts[i] += weight*c
    assert all(c%factorial(n)==0 for c in counts)
    return [c//factorial(n) for c in counts]

def direct(n, cutoff):
    # Sorting the columns canonically labels each orbit.
    level = {tuple(() for _ in range(n))}
    counts = [1]
    for i in range(cutoff):
        new = set()
        for cols in level:
            for row in product(range(n+2+i), repeat=n):
                if any(le(a,row) for a in zip(*cols)):
                    continue
                new.add(tuple(sorted(x+(y,) for x,y in zip(cols,row))))
        level=new
        counts.append(len(level))
    return counts

if __name__ == "__main__":
    assert orbits(0)==[1,1]
    assert orbits(1)==[1,3,3,1]
    for n,c in [(2,4),(3,2)]:
        terms = orbits(n,c)
        assert terms==direct(n,c)
        print(n,terms)
