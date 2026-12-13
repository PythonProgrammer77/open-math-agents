"""Exact marked-charge certificate for the adjacent-or-opposite-12 theorem.

The generic graph6 reader and enumerator below use no LP packages.  Give
--tight-json FILE to retain every tight graph index and every tight labelled
quartet.  Orders 0, 1, and 2 are supplied directly.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import argparse
import json


import os
ROOT = Path(os.environ.get("RAMSEY_CATALOG", Path(__file__).resolve().parent))
GROUPS = (0, 10, 11, 12, 13)
DEGREE_PAIRS = tuple(combinations_with_replacement(range(1, 5), 2))
EDGES = tuple(combinations(range(4), 2))
OPPOSITE = tuple(EDGES.index(tuple(v for v in range(4) if v not in e)) for e in EDGES)
PRICES = (
    (-240, -240, -280, -240, -480, -400, -360, -320, -280, -240),
    (0, 116, 320, 87, 528, 616, 367, 440, 323, 322),
    (0, 0, 0, 0, 960, 800, 720, 640, 560, 480),
    (0, 0, 0, 0, 0, 0, 0, 1360, 1280, 1200),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 1200),
)
PRICE = {(c, degrees): p for c, row in zip(GROUPS, PRICES)
         for degrees, p in zip(DEGREE_PAIRS, row)}


def decode(line):
    n = line[0] - 63
    bits = ''.join(f'{char - 63:06b}' for char in line[1:])
    vertices = [0] * n
    for v in range(n):
        for u in range(v):
            if bits[v * (v - 1) // 2 + u] == '1':
                vertices[u] |= 1 << v
                vertices[v] |= 1 << u
    return tuple(vertices)


def catalog():
    groups = [[()], [(0,)], [(0, 0), (2, 1)]]
    for c in range(3, 14):
        lines = (ROOT / f'r35_{c}.g6').read_bytes().splitlines()
        graphs = [decode(line) for line in lines]
        assert all(len(g) == c for g in graphs)
        groups.append(graphs)
    return groups


def check_links():
    observed = set()
    tight = defaultdict(list)
    by_order = Counter()
    least_positive = None
    for c, graphs in enumerate(catalog()):
        group = c if c >= 10 else 0
        for index, adj in enumerate(graphs, 1):
            degrees = [a.bit_count() for a in adj]
            if c >= 10:
                assert min(degrees) >= 1
            total = 0
            for a, b in combinations(range(c), 2):
                if adj[a] >> b & 1:
                    role = group, tuple(sorted((degrees[a], degrees[b])))
                    observed.add(role)
                    total += PRICE[role]
            minimum = 120 * (43 * (2*c - 19) + 7 - 48 * (c >= 10) + 42 * (c % 2 == 0))
            slack = total - minimum
            assert slack >= 0, (c, index, slack)
            if slack:
                least_positive = min(slack, least_positive or slack)
            else:
                tight[c].append(index)
            by_order[c] += 1
    assert set(tight) == {9, 10, 11, 12, 13}
    assert {c:len(ids) for c, ids in tight.items()} == {9:182, 10:10, 11:105, 12:1, 13:1}
    return observed, dict(tight), list(by_order.values()), least_positive


def signatures():
    yield (0,) * 6
    for j in range(6):
        for c in range(10, 14):
            yield tuple(c if i == j else 0 for i in range(6))
    for j, k in enumerate(OPPOSITE):
        if j < k:
            for c, d in product((10, 11), repeat=2):
                yield tuple(c if i == j else d if i == k else 0 for i in range(6))


def check_quartets(observed):
    tight = []
    by_codes = Counter()
    total = 0
    least_positive = None
    for triangle_degrees in product(range(1, 5), repeat=4):
        opposite_roles = [tuple(sorted(triangle_degrees[v] for v in EDGES[k])) for k in OPPOSITE]
        for codes in signatures():
            roles = list(zip(codes, opposite_roles))
            if not all(role in observed for role in roles):
                continue
            total += 1
            slack = -sum(PRICE[role] for role in roles)
            assert slack >= 0, (triangle_degrees, codes, slack)
            if slack:
                least_positive = min(slack, least_positive or slack)
            else:
                tight.append((triangle_degrees, codes))
                by_codes[tuple(sorted(c for c in codes if c))] += 1
    assert set(by_codes) == {(10, 11), (11, 11), (12,), (13,)}
    return tight, by_codes, total, least_positive


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tight-json', type=Path)
    args = parser.parse_args()
    observed, links, orders, h_gap = check_links()
    quartets, by_codes, total, q_gap = check_quartets(observed)
    print('links by order 0..13', orders, 'total', sum(orders), 'least strictly positive slack', h_gap)
    print('tight links by order', {c:len(ids) for c, ids in links.items()})
    print('tight order 10 IDs', links[10], 'tight order 12 ID', links[12])
    print('all feasible labeled unwanted quartet roles', total, 'least strictly positive slack', q_gap)
    print('tight labeled quartet roles', len(quartets), 'by heavy codes', dict(sorted(by_codes.items())))
    if args.tight_json:
        args.tight_json.write_text(json.dumps({'links':links, 'quartets':quartets}, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
