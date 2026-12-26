"""Exact rational comparisons after exponentiating to base two. Standard Python."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from functools import reduce
from operator import or_


def check(F, n):
    top = (1<<n)-1
    source = Fraction(1)
    for S in range(top+1):
        m = sum((T & S) == T for T in F)
        source *= Fraction(m**m)**((-1)**(n-S.bit_count()))
    counts = [sum(reduce(or_, C, 0) == top for C in combinations(F,k)) for k in range(len(F)+1)]
    exponents = [sum(counts[k]*comb(k,j)*(-1)**(k-j) for k in range(j,len(counts))) for j in range(len(counts))]
    computed = prod(Fraction(j**j)**e for j,e in enumerate(exponents))
    assert source == computed
    return source


if __name__ == "__main__":
    total = 0
    for n in range(5):
        m = 1<<n
        for mask in range(1<<(m-1), 1<<m):
            F = [t for t in range(m) if mask & (1<<t)]
            if all(x|y in F for x,y in combinations(F,2)):
                check(F,n)
                total += 1
    print("Union-closed families containing the full set checked:", total)
    assert check([1,2,3],2) == 27
    assert check([0,1,2,3],2) == 16
    assert check([1,3,7],3) == Fraction(27,4)
    print("All examples agree.")
