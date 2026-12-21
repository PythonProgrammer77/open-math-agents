"""Exact two-coordinate MacWilliams rules through weight 40, without sparsity."""
from itertools import product
from math import comb
import json
from pathlib import Path

from MarkedPairSparse import marked_words
from PairDesign import kraw
from SignedPairDesign import coefficients

HERE = Path(__file__).resolve().parent
LAMBDA = 109690952800


def choose(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def weight_factor(k):
    return choose(51-k, 38)


def base(k):
    return choose(51-k, 39)


def entry(coeffs, index):
    return coeffs[index] if 0 <= index < len(coeffs) else 0


def unsigned(syndrome, k, x, y):
    t = int(x != 0) + int(y != 0)
    if syndrome:
        return base(k) + weight_factor(k) * (t == 2)
    return base(k-1) - 2*weight_factor(k) * (t == 0)


def signed_contribution(coeffs, syndrome, weight, x, y, e, h):
    ex, hy = e*x % 3, h*y % 3
    j = weight - int(x != 0) - int(y != 0) + int((ex+hy-syndrome) % 3 != 0)
    primal = 0
    if ex == hy == syndrome:
        assert j % 3 == 0
        primal = 3*choose(52-j//3, 39)
    return primal - entry(coeffs, j)


def verify():
    dual = json.loads((HERE/'pair-design-certificate.json').read_text())
    marked = coefficients()
    for r in range(52):
        assert sum(x*kraw(155, 3*r, j) for j,x in enumerate(dual)) == 3**76*choose(51-r,38)
    for s in (0, 1):
        for k in range(53):
            w = 3*k + s
            if w > 157:
                continue
            for x, y in product((0, 1, -1), repeat=2):
                t = int(x != 0) + int(y != 0)
                if not (t <= w <= 155 + t):
                    continue
                lhs = entry(dual, w-t) - int(s == t == 0)*weight_factor(k)
                assert lhs == unsigned(s,k,x,y)
                vals = {(e,h): signed_contribution(marked,s,w,x,y,e,h)
                        for e,h in product((1,-1),repeat=2)}
                diff = vals[1,1]-vals[-1,-1]+vals[1,-1]-vals[-1,1]
                rhs = weight_factor(k)*x*(52*int(y!=0)-k) if s else 0
                assert 13*diff == 2*rhs
    unsigned_total = 0
    first_to_second = second_to_first = 0
    for (s,o,p,w), n in marked_words().items():
        k = w//3
        unsigned_total += n * unsigned(s,k,o,p)
        if s == 1:
            x = (0,1,-1)[o]
            y = (0,1,-1)[p]
            first_to_second += n*weight_factor(k)*x*(52*int(y!=0)-k)
            second_to_first += n*weight_factor(k)*y*(52*int(x!=0)-k)
    assert unsigned_total == -2*LAMBDA
    assert first_to_second == second_to_first == 0
    print('Unsigned signed-coset and kernel coefficients verified at all possible weights and coordinate marks.')
    print('Ordered signed incidence identity verified; every kernel contribution cancels.')
    print('Sparse unsigned contribution:', unsigned_total, 'sparse signed contributions:', first_to_second, second_to_first)


if __name__ == '__main__':
    verify()
