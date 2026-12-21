"""Canonical four-axis boundary when the vertex-zero shortening has dimension two."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json

AXES = range(4)
SYMBOLS = range(10)
PAIRS = tuple(combinations(AXES, 2))


def value(x):
    return (x % 9 // 3, x % 3)


def opposite(x):
    if x in (0, 9):
        return 9-x
    a, b = value(x)
    return 3*(-a % 3) + (-b % 3)


def projections(row):
    return tuple((i, j, row[i], row[j]) for i,j in PAIRS)


def allowable(row):
    return (all(opposite(row[i]) != row[j] for i,j in PAIRS)
            and all(sum(value(x)[k] for x in row) % 3 == 0 for k in (0,1)))


def verified(rows):
    expected = {(i,j,x,y) for i,j in PAIRS for x,y in product(SYMBOLS,repeat=2)
                if opposite(x) != y}
    assert len(rows) == 90 and all(allowable(row) for row in rows)
    assert Counter(k for row in rows for k in projections(row)) == Counter(expected)
    assert Counter(sum(x in (0,9) for x in row) for row in rows) == {4:2,1:64,0:24}


def search(artifact):
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    rows = [row for row in product(SYMBOLS,repeat=4) if allowable(row)]
    base = {key:[] for i,j in PAIRS for x,y in product(SYMBOLS,repeat=2)
            if opposite(x) != y for key in [(i,j,x,y)]}
    for k,row in enumerate(rows,1):
        for key in projections(row):
            base[key].append(k)
    ids = IDPool(start_from=len(rows)+1)
    with Solver(name='cadical195') as solver:
        for group in base.values():
            solver.append_formula(CardEnc.equals(group, 1, vpool=ids, encoding=EncType.seqcounter))
        # The unique equal triple for label 1 can be moved to axes 0,1,2.
        # Simultaneously swap both zero names in every group to fix its fourth symbol.
        solver.add_clause([rows.index((1,1,1,0))+1])
        ok = solver.solve()
        print('candidate rows',len(rows),'pairs',len(base),'satisfiable',ok,flush=True)
        if ok:
            chosen = [row for k,row in enumerate(rows) if solver.get_model()[k]>0]
            verified(chosen)
            artifact.write_text(json.dumps(chosen,separators=(',',':'))+'\n')


def cyclic():
    # Develop nine base traces by translation mod 10. The three non-tree matchings shift by 5.
    a = [1,3,2,7,9,8,4,6,5]
    b = [1,5,9,6,2,4,8,7,3]
    rows = [tuple((t+x)%10 for x in (0,i,u,v)) for i,u,v in zip(range(1,10),a,b)
            for t in range(10)]
    for i,j in PAIRS:
        proj = [(row[i],row[j]) for row in rows]
        drop = 0 if i==0 else 5
        assert set(proj) == {(x,y) for x,y in product(SYMBOLS,repeat=2) if (y-x)%10!=drop}
        assert len(set(proj))==90
    return rows


if __name__=='__main__':
    import sys
    here = Path(__file__).resolve().parent
    cyclic()
    if '--search' in sys.argv:
        search(here/'private-dimension-two.json')
    elif (here/'private-dimension-two.json').exists():
        verified(json.loads((here/'private-dimension-two.json').read_text()))
