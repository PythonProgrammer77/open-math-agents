"""Exact finite-field cross-checks for the nonvanishing examples in MO 128108.

Run with Python 3.10+ and assertions enabled. No external packages are needed.
The general proof over the complex numbers is in the accompanying note.
"""
from math import isqrt

P = 2521  # prime, with 1,...,9 dividing P-1


def diagram(n, m):
    """Symmetric order ideal, except for the size handled by a trace complement."""
    t = isqrt(m)
    t -= 1 - t % 2
    s = (m - t*t) // 2
    assert 0 <= s <= t*(n-t)
    cells = {(a, b) for a in range(t) for b in range(t)}
    arm = [(a, b) for a in range(t) for b in range(t, n)][:s]
    cells.update(arm)
    cells.update((b, a) for a, b in arm)
    assert len(cells) == m and (0, 0) in cells
    for a, b in cells:
        assert (b, a) in cells
        assert not a or (a-1, b) in cells
        assert not b or (a, b-1) in cells
    return sorted(cells)


def weyl(n, a, b, root):
    # S^a D^b, in zero-based coordinates.
    return [[pow(root, b*j, P) if i == (j+a) % n else 0
             for j in range(n)] for i in range(n)]


def product(A, B):
    n = len(A)
    C = [[0]*n for _ in range(n)]
    for i, row in enumerate(A):
        for j, a in enumerate(row):
            if a:
                for k, b in enumerate(B[j]):
                    C[i][k] = (C[i][k] + a*b) % P
    return C


def det(M):
    """Eliminate on a copy, keeping all entries reduced mod P."""
    A = [row[:] for row in M]
    d = 1
    for j, row in enumerate(A):
        if not row[j]:
            k = next((k for k in range(j+1, len(A)) if A[k][j]), None)
            if k is None:
                return 0
            A[k], A[j] = row, A[k]
            row = A[j]
            d = -d
        d = d*row[j] % P
        inv = pow(row[j], -1, P)
        support = [(k, x) for k, x in enumerate(row) if k > j and x]
        for below in A[j+1:]:
            if below[j]:
                f = below[j]*inv % P
                for k, x in support:
                    below[k] = (below[k] - f*x) % P
                below[j] = 0
    return d


def block_matrix(frame, commutator):
    n = len(frame[0])
    rows = []
    for X in frame:
        part = [[] for _ in range(n)]
        for Y in frame:
            YX = product(Y, X)
            if commutator:
                XY = product(X, Y)
                for r, a, b in zip(part, XY, YX):
                    r.extend((s-t) % P for s, t in zip(a, b))
            else:
                for r, b in zip(part, YX):
                    r.extend(b)
        rows.extend(part)
    return rows


def special(n):
    """Basis of sl_n intersected with the annihilator of S and 2H."""
    def unit(i, j):
        return [[int((a, b) == (i, j)) for b in range(n)] for a in range(n)]

    def combine(*terms):
        return [[sum(c*M[a][b] for c, M in terms) % P
                 for b in range(n)] for a in range(n)]
    # Off the diagonal and cyclic superdiagonal, no restriction occurs.
    frame = [unit(i, j) for i in range(n) for j in range(n)
             if j != i and j != (i+1) % n]
    frame += [combine((1, unit(i, (i+1) % n)), (-1, unit(0, 1)))
              for i in range(1, n)]
    # Second differences annihilate both constant and linear sequences.
    frame += [combine((1, unit(i, i)), (-2, unit(i+1, i+1)), (1, unit(i+2, i+2)))
              for i in range(n-2)]
    for X in frame:
        assert sum(X[i][(i+1) % n] for i in range(n)) % P == 0
        assert sum((2*i-n+1)*X[i][i] for i in range(n)) % P == 0
    return frame


def test(n, m, root):
    if m == n*n-2:
        frame = special(n)
    else:
        cells = diagram(n, m)
        frame = [weyl(n, a, b, root) for a, b in cells if (a, b) != (0, 0)]
        # Independent scalar interpolation check.
        M = [[pow(root, a*d-b*c, P) for c, d in cells] for a, b in cells]
        assert det(M)
    assert len(frame) == m-1
    assert all(sum(X[i][i] for i in range(n)) % P == 0 for X in frame)
    d = det(block_matrix(frame, True))
    augmented = [weyl(n, 0, 0, root)] + frame
    assert d and d == det(block_matrix(augmented, False))  # k=m-1 is even


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert all(P % d for d in range(2, isqrt(P)+1))
    for n in range(2, 10):
        root = next(r for r in range(2, P)
                    if pow(r, n, P) == 1 and all(pow(r, i, P) != 1 for i in range(1, n)))
        sizes = range(3, n*n+1, 2)
        for m in sizes:
            test(n, m, root)
        print(f'n={n}: {len(sizes)} even dimensions passed')
    print('All original determinants are nonzero and agree with the augmented ones.')


if __name__ == '__main__':
    main()
