"""Diagonal pencil for a 3-CNF on distinct variables in each clause."""
from itertools import product, combinations


def diagonal_data(nvars, clauses):
    n = max(nvars, (len(clauses)+1)//2)
    mt = [[0]*n for _ in range(2*n)]
    for r, clause in enumerate(clauses):
        assert len(clause) == len(set(map(abs,clause))) == 3
        for literal in clause:
            assert 1 <= abs(literal) <= nvars
            mt[r][abs(literal)-1] = -1 if literal > 0 else 1
    return mt  # Row r gives the r-th entries of all M diagonals. A is I.


if __name__ == '__main__':
    clauses = list(product((1,-1),(2,-2),(3,-3)))
    count = 0
    for size in range(9):
        for formula in combinations(clauses,size):
            data = diagonal_data(3,formula)
            for x in product((-1,1),repeat=len(data[0])):
                ok = all(any(y*x[abs(y)-1]>0 for y in c) for c in formula)
                g = max(abs(1+sum(t*b for t,b in zip(x,r))) for r in data)
                assert g<=2 if ok else g==4
                count += 1
    print(count, "padded formula/vertex pairs checked")
