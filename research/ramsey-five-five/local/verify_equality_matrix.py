"""Check the exact relation and each explicitly supplied rooted union witness."""
import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def decode(word):
    order = ord(word[0]) - 63
    digits = [ord(ch) - 63 for ch in word[1:]]
    require(1 <= order <= 62 and len(digits) == (order * (order - 1) // 2 + 5) // 6, 'graph6 order or length')
    require(all(0 <= d < 64 for d in digits), 'graph6 digit')
    graph = [0] * order
    k = 0
    for v in range(order):
        for u in range(v):
            if digits[k // 6] >> (5 - k % 6) & 1:
                graph[u] |= 1 << v
                graph[v] |= 1 << u
            k += 1
    return graph


def checked_union(word):
    graph = decode(word)
    n = len(graph)
    all_vertices = (1 << n) - 1
    require(n == 35 and graph[0] & 2 and graph[0].bit_count() == 23 and graph[1].bit_count() == 24, 'union order or marked degrees')
    require(graph[0] | graph[1] == all_vertices and (graph[0] & graph[1]).bit_count() == 12, 'union coverage or overlap')
    require(sum((graph[i] & graph[0]).bit_count() for i in vertices(graph[0])) == 206, 'triangle count at first root')
    complement = [all_vertices ^ (1 << v) ^ graph[v] for v in range(n)]
    for color in (graph, complement):
        for i in range(n):
            for j in vertices(color[i] & ~((1 << (i + 1)) - 1)):
                common = color[i] & color[j]
                for u in vertices(common):
                    further = common & color[u] & ~((1 << (u + 1)) - 1)
                    for v in vertices(further):
                        require(not further & color[v], 'monochromatic five-set in union')
    return graph


def induced_on(graph, v):
    selected = list(vertices(graph[v]))
    result = [sum(1 << j for j, y in enumerate(selected) if graph[x] >> y & 1) for x in selected]
    return result, selected.index(1 - v)


def isomorphic(source, source_point, target, target_point):
    n = len(source)
    if len(target) != n:
        return False

    def labels(g, p):
        d = [row.bit_count() for row in g]
        return [(i == p, d[i], tuple(sorted(d[j] for j in vertices(g[i])))) for i in range(n)]

    sl, tl = labels(source, source_point), labels(target, target_point)
    initial = [sum(1 << j for j in range(n) if sl[i] == tl[j]) for i in range(n)]

    def search(rest, domains):
        if not rest:
            return True
        i = min(vertices(rest), key=lambda u: domains[u].bit_count())
        after = rest ^ (1 << i)
        for j in vertices(domains[i]):
            new = domains.copy()
            for k in vertices(after):
                matching_color = target[j] if source[i] >> k & 1 else ~target[j]
                new[k] &= ~(1 << j) & matching_color
                if not new[k]:
                    break
            else:
                if search(after, new):
                    return True
        return False

    return search((1 << n) - 1, initial)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('left_catalog', type=Path)
    parser.add_argument('right_catalog', type=Path)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('alignment_list', type=Path)
    parser.add_argument('recomputed', nargs='+', type=Path)
    args = parser.parse_args()

    def read_alignments(paths):
        values = Counter()
        for path in paths:
            with path.open() as f:
                for line in f:
                    entry = tuple(map(int, line.split()))
                    require(len(entry) == 17 and entry[4] == 12, 'alignment format')
                    values[entry] += 1
        return values

    frozen = read_alignments([args.alignment_list])
    rerun = read_alignments(args.recomputed)
    require(rerun == frozen and len(frozen) == 1365 and max(frozen.values()) == 1, 'unequal or repeated alignment lists')
    pair_counts = Counter(entry[:4] for entry in frozen)
    lefts = {pair[0] for pair in pair_counts}
    rights = {pair[2] for pair in pair_counts}

    def load_selected(path, wanted, total):
        out = {}
        with path.open() as f:
            for index, line in enumerate(f, 1):
                if index in wanted:
                    out[index] = decode(line.strip())
        require(index == total and set(out) == wanted, 'catalogue length or missing record')
        return out

    lgraph = load_selected(args.left_catalog, lefts, 4424)
    rgraph = load_selected(args.right_catalog, rights, 352366)
    seen, viable_points = set(), defaultdict(set)
    with args.matrix.open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            t, p, r, q = (int(row[col]) for col in ('h23_catalog_line','h23_point','h24_catalog_line','h24_point'))
            key = (t, p, r, q)
            require(key not in seen and pair_counts[key] == int(row['admissible_alignments']) > 0, 'matrix incidence count')
            require(int(row['common_order']) == 12, 'matrix overlap order')
            seen.add(key)
            viable_points[t].add(p)
            graph = checked_union(row['union_graph6'])
            left, lp = induced_on(graph, 0)
            right, rp = induced_on(graph, 1)
            require(isomorphic(left, lp, lgraph[t], p), 'incorrect marked degree-23 neighborhood')
            require(isomorphic(right, rp, rgraph[r], q), 'incorrect marked degree-24 neighborhood')
    require(seen == set(pair_counts) and len(seen) == 1165, 'missing marked pairs')
    require(len(lefts) == 28 and len(rights) == 577 and all(len(q) == 1 for q in viable_points.values()), 'root position classification')
    print('1365 exact alignments matched the independent rerun; 1165 explicit union witnesses checked')
    print('28 order-23 types, one marked position each; 577 order-24 types; every common link has order 12')


if __name__ == '__main__':
    main()
