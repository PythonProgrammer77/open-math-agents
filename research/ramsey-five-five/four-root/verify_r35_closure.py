"""Prove completeness of the small (3,5) graph6 files by vertex extension.

Every retained extension must explicitly match a graph of the supplied next
order. Invariants only select candidates. A final check verifies the entire
isomorphism permutation. The last order is checked for extensions to 14.
"""
from collections import defaultdict
from itertools import combinations

from marked_equality import catalog


def independent(graph, vertices):
    return all(not (graph[a] >> b & 1) for a, b in combinations(vertices, 2))


def signatures(graph):
    degrees = [a.bit_count() for a in graph]
    return tuple((degrees[v], tuple(sorted((degrees[w], (graph[v] >> w) & 1,
                  (graph[v] & graph[w]).bit_count()) for w in range(len(graph)) if w != v)))
                 for v in range(len(graph)))


def isomorphism(source, labels, target, target_labels):
    n = len(source)
    choices = [tuple(j for j in range(n) if labels[i] == target_labels[j]) for i in range(n)]
    order = sorted(range(n), key=lambda i: len(choices[i]))
    image = [-1] * n

    def assign(k, used):
        if k == n:
            return True
        u = order[k]
        for v in choices[u]:
            if used >> v & 1:
                continue
            if any(((source[u] >> i) ^ (target[v] >> image[i])) & 1 for i in order[:k]):
                continue
            image[u] = v
            if assign(k + 1, used | (1 << v)):
                return True
        return False

    if not assign(0, 0):
        return False
    assert sorted(image) == list(range(n))
    assert all(not (((source[a] >> b) ^ (target[image[a]] >> image[b])) & 1)
               for a, b in combinations(range(n), 2))
    return True


def extensions(graph):
    n = len(graph)
    masks = []
    independent_fours = []
    for k in range(5):
        for vertices in combinations(range(n), k):
            if independent(graph, vertices):
                mask = sum(1 << v for v in vertices)
                masks.append(mask)
                if k == 4:
                    independent_fours.append(mask)
    for mask in masks:
        if all(mask & four for four in independent_fours):
            yield tuple(graph[v] | (((mask >> v) & 1) << n) for v in range(n)) + (mask,)


def main():
    levels = catalog() + [[]]
    assert levels[0] == [()]
    total = 0
    for n in range(14):
        bins = defaultdict(list)
        for index, graph in enumerate(levels[n + 1]):
            assert all(0 <= row < (1 << (n+1)) for row in graph)
            assert all(not (row >> i & 1) for i, row in enumerate(graph))
            assert all(((graph[a] >> b) & 1) == ((graph[b] >> a) & 1)
                       for a, b in combinations(range(n+1), 2))
            assert all(not (graph[a] & graph[b]) for a, b in combinations(range(n+1), 2) if graph[a] >> b & 1)
            assert not any(independent(graph, vs) for vs in combinations(range(n+1), 5))
            sig = signatures(graph)
            bucket = bins[tuple(sorted(sig))]
            assert not any(isomorphism(graph, sig, other, other_sig) for _, other, other_sig in bucket)
            bucket.append((index, graph, sig))
        seen = set()
        count = 0
        for source in levels[n]:
            for extension in extensions(source):
                count += 1
                sig = signatures(extension)
                for index, target, target_sig in bins[tuple(sorted(sig))]:
                    if isomorphism(extension, sig, target, target_sig):
                        seen.add(index)
                        break
                else:
                    raise AssertionError(('uncovered extension', n, source, extension))
        assert seen == set(range(len(levels[n+1])))
        total += count
        print(f'{n} -> {n+1}: {count} valid rooted extensions, {len(seen)} distinct targets', flush=True)
    print('total checked extension isomorphisms', total)


if __name__ == '__main__':
    main()
