"""An exact search for a switching of Paley(41) without a monochromatic five-set."""

import gzip
import itertools
import sys
from pathlib import Path


def paley(n=41):
    squares = {x*x % n for x in range(1, n)}
    return [sum(1 << j for j in range(n) if (j-i) % n in squares) for i in range(n)]


def constraints(graph):
    clauses = []
    for vertices in itertools.combinations(range(len(graph)), 5):
        r, *tail = vertices
        # The root is fixed to side zero in this local forbidden pattern.
        for t in (0, 1):
            label = {r: 0, **{v: ((graph[r] >> v) & 1) ^ t for v in tail}}
            if all((((graph[i] >> j) & 1) ^ label[i] ^ label[j]) == t
                   for i, j in itertools.combinations(tail, 2)):
                clause = tuple(-(i+1) if label[i] else i+1 for i in vertices)
                clauses.extend((clause, tuple(-literal for literal in clause)))
    return clauses


def direct(graph):
    # This separate check tests cliques directly and does not use the CNF.
    def has_clique(remaining, k, rows):
        if k == 1:
            return bool(remaining)
        while remaining.bit_count() >= k:
            bit = remaining & -remaining
            remaining ^= bit
            v = bit.bit_length()-1
            if has_clique(remaining & rows[v], k-1, rows):
                return True
        return False

    n = len(graph)
    red, blue = [0]*n, [0]*n
    nodes = 0
    def search(v, cut):
        nonlocal nodes
        nodes += 1
        if v == n:
            return cut
        prefix = (1 << v)-1
        for side in range(2 if v else 1):
            neighbors = prefix & (graph[v] ^ cut ^ -side)
            others = prefix ^ neighbors
            if has_clique(neighbors, 4, red) or has_clique(others, 4, blue):
                continue
            red[v], blue[v] = neighbors, others
            for u in range(v):
                place = 1 << v
                if neighbors & (1 << u):
                    red[u] |= place
                    blue[u] &= ~place
                else:
                    blue[u] |= place
                    red[u] &= ~place
            result = search(v+1, cut | (side << v))
            if result is not None:
                return result
        return None
    answer = search(0, 0)
    print("direct search nodes", nodes, "cut", answer)


if __name__ == "__main__":
    graph = paley()
    if sys.argv[1] == "direct":
        direct(graph)
    else:
        clauses = constraints(graph)
        with Path(sys.argv[1]).open("w") as f:
            print("p cnf", len(graph), len(clauses)+1, file=f)
            print("-1 0", file=f)
            for clause in clauses:
                print(*clause, 0, file=f)
