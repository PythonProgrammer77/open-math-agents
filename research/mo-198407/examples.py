"""Find an equal-rank split by a row sweep and basis exchanges.

split(M) returns a binary matrix Q or None if no split exists. Ranks
are computed by fraction-free elimination over the rationals. Run the
file to check every square binary matrix through order four.
"""

from math import gcd

def basis(M, indices):
    """Return indices of a basis for the indicated rows."""
    pivots = {}
    kept = []
    for i in indices:
        x = M[i]
        for j, y in pivots.items():
            if x[j]:
                x = [a*y[j] - x[j]*b for a, b in zip(x, y)]
                # Divide out common factors to keep the integers small.

                g = gcd(*x)
                if g > 1:
                    x = [a//g for a in x]
        if any(x):
            pivots[next(j for j,a in enumerate(x) if a)] = x
            kept.append(i)
    return kept

def rank(M):
    return len(basis(M, range(len(M))))

def complement(M, Q):
    return [[a-b for a,b in zip(x,y)] for x,y in zip(M,Q)]

def split(M):
    n = len(M)
    if not all(len(x)==n and all(a in (0,1) for a in x) for x in M):
        raise ValueError("Expected a square binary matrix")
    z = [0]*n
    def rows(S):
        S = set(S)
        return [list(x) if i in S else z.copy() for i,x in enumerate(M)]
    def tied(Q):
        return rank(Q) == rank(complement(M,Q))
    def pivot(S,T,v):
        for j in range(n):
            # Give T all entries in column j.
            Q = rows(T)
            for i in S+[v]:
                Q[i][j] = M[i][j]
            if tied(Q):
                return Q
            if M[v][j]:
                for U in (S,T):
                    Q = rows(U)
                    Q[v][j] = 1
                    if tied(Q):
                        return Q
        return None
    for k in range(n+1):
        a = len(basis(M,range(k)))
        b = len(basis(M,range(k,n)))
        if a == b:
            return rows(range(k))
        if a > b:
            break
    v = k-1
    S,T = list(range(v)), list(range(k,n))
    Q = pivot(S,T,v)
    if Q is not None:
        return Q
    for A,B in [(S,T),(T,S)]:
        C = basis(M,A)
        D = B.copy()
        for i in A:
            if i not in C:
                D.append(i)
                Q = rows(D)
                if tied(Q):
                    return Q
        for w in C:
            E = [i for i in C if i!=w]+[v]
            Q = rows(E)
            if tied(Q):
                return Q
            Q = pivot(E,D,w)
            if Q is not None:
                return Q
    return None
if __name__ == '__main__':
    for n in range(1,5):
        blocked = 0
        for m in range(1<<(n*n)):
            M = [[(m >> (i*n+j)) & 1 for j in range(n)] for i in range(n)]
            obstruction = (m.bit_count()%2 == 1 and
                           all(sum(v)<=1 for v in M) and
                           all(sum(v)<=1 for v in zip(*M)))
            Q = split(M)
            if Q is None:
                assert obstruction, M
                blocked += 1
                continue
            R = complement(M,Q)
            assert not obstruction and all(a in (0,1) for row in Q+R for a in row)
            assert rank(M) <= 2*rank(Q) and rank(Q)==rank(R)<=min(rank(M),(n+1)//2), M
        print(f"n={n}: checked {1<<(n*n)} matrices, {blocked} infeasible")
