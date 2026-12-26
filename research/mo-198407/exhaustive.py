"""Exhaustive check of the obstruction and bound for n = 1, 2, 3, 4.
Represent the entries of a binary matrix by the bits of an integer.
Use fraction-free row elimination over the integers for rational rank.
"""
from collections import Counter

def rank(rows):
    basis = {}
    for x in rows:
        for j,y in basis.items():
            if x[j]:
                x = [a*y[j] - x[j]*b for a,b in zip(x,y)]
        if any(x):
            basis[next(i for i,a in enumerate(x) if a)] = x
    return len(basis)

def test(n):
    size = 1 << (n*n)
    ranks = []
    blocked = []
    for m in range(size):
        rows = [[(m >> (i*n+j)) & 1 for j in range(n)] for i in range(n)]
        ranks.append(rank(rows))
        blocked.append(m.bit_count()%2 == 1 and
                       all(sum(v) <= 1 for v in rows) and
                       all(sum(v) <= 1 for v in zip(*rows)))
    summary = Counter()
    for m,r in enumerate(ranks):
        best = n+1
        q = m
        while True:
            if ranks[q] == ranks[m^q]:
                best = min(best,ranks[q])
                if 2*best <= r+1:
                    break
            if not q:
                break
            q = (q-1) & m
        if (best == n+1) != blocked[m]:
            raise ValueError(('obstruction',n,m,best))
        if best <= n and not (r <= 2*best and best <= min(r,(n+1)//2)):
            raise ValueError(('bound',n,m,r,best))
        summary[r,None if best > n else best] += 1
    print(f'n={n}: {size} matrices, {sum(blocked)} infeasible')
    print('Counts by (rank, minimum), None for infeasible:',dict(summary))
if __name__ == '__main__':
    for n in range(1,5):
        test(n)
