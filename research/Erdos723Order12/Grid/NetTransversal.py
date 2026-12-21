"""Count new lines in labeled order-twelve nets by matching two halves."""
from collections import Counter
from pathlib import Path

def count_halves(rows, targets):
    # Distinct 4-bit fields suffice because every candidate half has six points
    # and target label multiplicities are at most twelve. Test quotas before
    # subtraction so complementary signatures never borrow between fields.
    directions = list(zip(*rows))
    axis = next(j for j, values in enumerate(directions) if len(set(values)) == 12)
    groups = [tuple(row for row in rows if row[axis] == key) for key in sorted(set(directions[axis]))]
    assert len(groups) == 12 and all(len(group) == 12 for group in groups)
    top = sum(x << (4*j) for j,x in enumerate(targets))
    weights = {row: sum(1 << (4*j) for j in row) for row in rows}
    def profiles(half):
        counts = Counter()
        rest = list(targets)
        def visit(level, signature):
            if level == 6:
                counts[signature] += 1
                return
            for row in half[level]:
                if all(rest[j] for j in row):
                    for j in row:
                        rest[j] -= 1
                    visit(level + 1, signature + weights[row])
                    for j in row:
                        rest[j] += 1
        visit(0,0)
        return counts
    first = profiles(groups[::2])
    last = profiles(groups[1::2])
    count = sum(n*last.get(top-sig,0) for sig,n in first.items())
    return count, tuple(map(sum, (first.values(),last.values()))), (len(first),len(last))


def labeled_rows(basis):
    from NetOverlay import ROWS, masks
    groups = []
    targets = []
    for j in range(7):
        labels = ([sum(((masks(z)[j] >> a) & 1) << k for k,z in enumerate(basis))
                   for a in range(12)] if basis else list(range(12)))
        keys = sorted(set(labels))
        start = len(targets)
        groups.append([start+keys.index(label) for label in labels])
        targets.extend(labels.count(key) for key in keys)
    rows = [tuple(groups[j][a] for j,a in enumerate(row)) for row in ROWS]
    assert all(sum(c in row for row in rows) == 12*n for c,n in enumerate(targets))
    return rows,targets

def smith_test(rows,targets):
    from flint import fmpz_mat
    mat = [[int(j in row) for j in range(len(targets))] for row in rows]
    def diagonal(a):
        form = fmpz_mat(a).snf()
        return Counter(int(form[j,j]) for j in range(len(targets)))
    bare, augmented = diagonal(mat), diagonal(mat+[list(targets)])
    assert bare == augmented
    return dict(sorted(bare.items()))

def new_class():
    import json
    from itertools import combinations
    from NetOverlay import AFF, ROWS, binary_span, relation
    obj = json.loads(Path(__file__).with_name('balanced-eighth.json').read_text())
    basis = [int(z,16) for z in obj['bases']]
    lines = [int(z,16) for z in obj['cover']]
    assert len(basis) == 6 and len(lines) == 12 and all(l.bit_count() == 12 for l in lines)
    assert all(a&b == 0 for a,b in combinations(lines,2)) and sum(lines) == AFF
    width = Counter(relation(z) for z in binary_span(basis))
    assert min(width.keys()-{0}) >= 5
    rows,t = labeled_rows(basis)
    fine = {sum(1<<k for k,row in enumerate(ROWS) if row[j]==s)
            for j in range(7) for s in range(12)}
    assert not any(l in fine for l in lines)
    for line in lines:
        h = Counter(c for k,row in enumerate(rows) if line>>k&1 for c in row)
        assert [h[j] for j in range(len(t))] == t
    return dict(sorted(width.items())),[len(set(a)) for a in zip(*rows)]

if __name__ == '__main__':
    import argparse
    from NetOverlay import BASES
    from NetChartChange import ALT
    parser = argparse.ArgumentParser()
    parser.add_argument('--export',type=Path)
    parser.add_argument('--smith',action='store_true')
    args = parser.parse_args()
    checks = [('rank57',BASES,(9358,9705)),('rank65',ALT,(1881,1606)),('full',[],(108,156))]
    for name,basis,halves in checks:
        rows,t = labeled_rows(basis)
        actual = count_halves(rows,t)
        assert actual == (0,halves,halves)
        print(name,actual)
        if args.smith:
            print('Integer invariant factors and multiplicities',smith_test(rows,t))
        if args.export:
            args.export.mkdir(exist_ok=True,parents=True)
            file = args.export/(name+'.dat')
            file.write_text(str(len(t))+'\n'+' '.join(map(str,t))+'\n'+
                            '\n'.join(' '.join(map(str,row)) for row in rows)+'\n')
    print('Varying labels gives a balanced eighth class',new_class())
