"""Check integer subset-rank counts, adjacent flags and the two matroid activity polynomials."""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def transform(row, q, k):
    """Ordinary Hamming transform of an ordered-word union spectrum."""
    n = len(row) - 1
    previous = [1] * (n + 1)
    current = [(q - 1) * n - q * i for i in range(n + 1)]
    result = []
    for j in range(n + 1):
        if j < 2:
            values = previous if j == 0 else current
        else:
            numerators = [((q - 1)*n - q*i - (q - 2)*(j - 1))*v - (q - 1)*(n - j + 2)*u
                          for i, (v, u) in enumerate(zip(current, previous))]
            assert all(v % j == 0 for v in numerators)
            values = [v // j for v in numerators]
            previous, current = current, values
        z = sum(a*b for a, b in zip(values, row))
        assert z % (q**k) == 0
        result.append(z // (q**k))
    return result


def contained(unions):
    n = len(unions) - 1
    return [sum(count * comb(n - u, j - u) for u, count in enumerate(unions[:j + 1]))
            for j in range(n + 1)]


def adjacent_flags(left, right, j, n):
    """Match integer supplies and demands via the allowed single-point extensions."""
    source, sink = 'source', 'sink'
    caps = defaultdict(dict)

    def edge(a, b, capacity):
        caps[a][b] = capacity
        caps[b][a] = 0

    total = (n - j)*sum(left.values())
    assert total == (j + 1)*sum(right.values())
    for state, count in left.items():
        edge(source, (0, state), (n - j)*count)
        e, t = state
        for successor in {(e, t), (e, t + 1), (1, t)}.intersection(right):
            edge((0, state), (1, successor), total)
    for state, count in right.items():
        edge((1, state), sink, (j + 1)*count)
    required = total
    while required:
        parent = {source: None}
        todo = deque([source])
        while todo and sink not in parent:
            a = todo.popleft()
            for b, value in caps[a].items():
                if value and b not in parent:
                    parent[b] = a
                    todo.append(b)
        assert sink in parent, (j, required)
        b, amount = sink, required
        while b != source:
            amount = min(amount, caps[parent[b]][b])
            b = parent[b]
        b = sink
        while b != source:
            a = parent[b]
            caps[a][b] -= amount
            caps[b][a] += amount
            b = a
        required -= amount


def middle_flags(layer, k):
    """Match the central flags after identifying an edge with its complementary edge."""
    counts = {state: (k + 1)*count for state, count in layer.items()}
    carry = 0
    for t in range(k + 2):
        right = counts.get((0, t), 0) - carry
        left = counts.get((1, t), 0)
        internal = min(right, left)
        internal -= (right - internal) % 2
        assert internal >= 0
        # Both endpoints of each leftover flag pair belong to class (0,t).
        assert (right - internal) % 2 == 0
        carry = left - internal
    assert carry == 0


def add_term(table, a, b, count):
    """Accumulate count times (X-1)^a (Y-1)^b using integer coefficients."""
    assert min(a, b) >= 0
    for i in range(a + 1):
        x = count*comb(a, i)*(-1)**(a - i)
        for h in range(b + 1):
            table[i, h] += x*comb(b, h)*(-1)**(b - h)


def verify(layers, unions):
    n = len(layers) - 1
    k = (n - 1)//2
    assert n == 2*k + 1
    parts = [Counter(), Counter()]
    ordinary = [Counter(), Counter()]
    coranks = [[], []]
    for j, layer in enumerate(layers):
        assert sum(layer.values()) == comb(n, j)
        for (e, t), count in layer.items():
            assert isinstance(count, int) and count > 0 and e in (0, 1) and 0 <= t <= k
            assert layers[n - j].get((1 - e, t + e + k - j)) == count
            # A shortened kernel is totally isotropic in the standard ternary dot product.
            assert t <= j//2 - int(j % 4 == 2)
            add_term(parts[e], k - j + t + e, t, count)
            add_term(ordinary[0], k + 1 - j + t, t, count)
            add_term(ordinary[1], k - j + t + e, t + e, count)
        for side in (0, 1):
            coranks[side].append(Fraction(sum(x*(t + side*e) for (e, t), x in layer.items()), comb(n, j)))
    for side in (0, 1):
        for degree, row in enumerate(unions[side], 1):
            assert len(row) == n + 1 and sum(row) == 3**((k + side)*degree)
            expected = contained(row)
            for j, layer in enumerate(layers):
                assert expected[j] == sum(count*3**(degree*(t + side*e)) for (e, t), count in layer.items())
        # Average nullity has increasing increments by supermodularity.
        assert all(a + c >= 2*b for a, b, c in zip(coranks[side], coranks[side][1:], coranks[side][2:]))
    for u, v in (parts, ordinary):
        assert min(u.values()) >= 0 and min(v.values()) >= 0
        assert all(u[i,h] == v[h,i] for i,h in u)
        assert all(v[i,h] == u[h,i] for i,h in v)
    for j in range(k):
        adjacent_flags(layers[j], layers[j + 1], j, n)
    # Complement gives the same integer flows on the upper half.
    middle_flags(layers[k], k)
    return sum(v > 0 for table in parts for v in table.values())


def subspace_spectra(layers, verify_small):
    """Invert the subset sums to count subspaces of every dimension by their exact support."""
    from functools import cache
    n = len(layers) - 1
    k = (n - 1)//2

    @cache
    def gaussian(d, h):
        if h < 0 or h > d:
            return 0
        if h == 0 or h == d:
            return 1
        return gaussian(d-1,h-1) + 3**h*gaussian(d-1,h)

    bounds = []
    for side in (0,1):
        code = []
        for h in range(k + 2):
            counts = [sum(x*gaussian(t+side*e,h) for (e,t),x in layer.items()) for layer in layers]
            row = [sum((-1)**(u-j)*comb(n-j,u-j)*v for j,v in enumerate(counts[:u+1]) if v)
                   for u in range(n+1)]
            assert min(row) >= 0 and sum(row) == gaussian(k+side,h)
            assert contained(row) == counts
            code.append(row)
        bounds.append(code)
    kernel, whole = bounds
    assert all(a <= b for c,d in zip(kernel,whole) for a,b in zip(c,d))
    for side, code in enumerate(bounds):
        for h in range(1,k+side):
            up, down = gaussian(k+side-h,1), gaussian(h+1,1)
            for u in range(n+1):
                assert up*code[h][u] >= max(0,down-u)*code[h+1][u]
    first = lambda row: next(u for u,v in enumerate(row) if v)
    a = {first(row) for row in kernel[1:k+1]}
    b = {n+1-first(row) for row in whole[1:k+2]}
    assert a.isdisjoint(b) and a.union(b) == set(range(1,n+1))
    if verify_small:
        from GenusTwo import arrangements, regions
        from math import factorial
        fixed = Counter()
        for m, cases in enumerate(arrangements(12,6)):
            if m < 4:
                continue
            for geom, count in cases.items():
                cells = regions(12,m,geom)
                size = n-cells.get(0,0)
                fixed[m,size,size-cells.get(2**m-1,0)] += count
        assert all(v % factorial(m) == 0 for (m,u,w),v in fixed.items())
        geom_c, geom_d = Counter(), Counter()
        for (m,u,w),v in fixed.items():
            count = v // factorial(m)
            geom_c[m-1,w] += count
            geom_d[m,u] += count
        for (h,u),v in geom_c.items():
            assert kernel[h][u] >= v
        for (h,u),v in geom_d.items():
            assert whole[h][u] - kernel[h][u] >= v
        assert all(whole[4][u] == geom_d[4,u] for u in range(52))
        assert all(kernel[4][u] == geom_c[4,u] for u in range(58))
        assert all(whole[5][u] == geom_d[5,u] for u in range(56))
        print('All dimensions 0 through 79 have nonnegative integral subspace-support counts, '
              'including the transverse counts, the Gaussian totals, Wei duality, '
              'the hyperplane flag bounds and the classified small four- and five-spaces.')
    return bounds


def order_twelve():
    n, k = 157, 78
    raw = json.loads((HERE/'subset-rank-witness.json').read_text())
    assert len(raw) == k + 1
    lower = []
    for j, rows in enumerate(raw):
        layer = {(e,t):count for e,t,count in rows}
        assert len(layer) == len(rows)
        for (e,t) in layer:
            for h, known in ((t, [0,24,36,46]), (t+e, [0,13,25,36])):
                minsize = known[h] if h < len(known) else known[-1] + h-len(known)+1
                assert j >= minsize
        lower.append(layer)
    layers = lower + [{(1-e,t+e+k-j):v for (e,t),v in lower[j].items()} for j in range(k,-1,-1)]
    row = json.loads((HERE.parent/'Enumerators/hamming-witness.json').read_text())['witness']
    src = HERE/'joint-family'
    one = [v if i % 3 == 0 else 0 for i,v in enumerate(row)]
    two = list(map(int,json.loads((src/'genus-two-common-integer.json').read_text())['kernel_ordered_pairs']))
    three = list(map(int,json.loads((src/'genus-three-all-positive-integer.json').read_text())))
    assert transform(one,3,k) == row
    subspace_spectra(layers, True)
    num = verify(layers, [[one,two,three],[row,transform(two,9,k),transform(three,27,k)]])
    print('Verified integer subset ranks at all 158 sizes, all 157 adjacent flag levels, '
          'both ordinary Tutte polynomials and',num,'positive perspective coefficients.')


def control():
    from TripleControl import basis, plane
    n = 13
    layers = [Counter() for _ in range(n+1)]
    rank = len(basis(plane))
    words = [[[] for _ in range(3)] for _ in range(2)]
    for mask in range(1<<n):
        cols = [i for i in range(n) if mask>>i&1]
        off = [i for i in range(n) if not mask>>i&1]
        t = len(cols)-len(basis([[row[i] for i in cols] for row in plane]))
        d = rank-len(basis([[row[i] for i in off] for row in plane]))
        layers[len(cols)][d-t,t] += 1
        for side, h in enumerate([t,d]):
            for g in range(3):
                words[side][g].append(3**((g+1)*h))
    spectra = [[],[]]
    for side, triple in enumerate(words):
        for arr in triple:
            for bit in range(n):
                for mask in range(1<<n):
                    if mask>>bit&1:
                        arr[mask] -= arr[mask ^ (1<<bit)]
            assert min(arr) >= 0
            row = [0]*(n+1)
            for mask, count in enumerate(arr):
                row[mask.bit_count()] += count
            spectra[side].append(row)
    subspace_spectra(layers, False)
    verify(layers,spectra)
    print('All subset-rank, complement, nesting, Tutte and genus-three identities passed on PG(2,3).')


if __name__ == '__main__':
    order_twelve()
    control()
