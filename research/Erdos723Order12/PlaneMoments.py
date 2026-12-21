"""Exact collinear-triple counts for 13-point subsets of a hypothetical order-12 plane.

For a uniformly selected point subset S, X is the number of collinear three-point
subsets of S. The calculation sums (X)_k over S for k=0,...,6, without assuming
any automorphisms, coordinates, or a plane construction.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, prod


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def falling(n, k):
    return factorial(k) * choose(n, k)


def arrangements(q, max_lines):
    """Counts for ordered distinct lines. Each mask is a point on two or more lines."""
    v = q * q + q + 1
    layers = [{(): 1}]
    for d in range(max_lines):
        if d > 5:
            raise ValueError('A seventh line can pass through three old intersections.')
        next_layer = Counter()
        for points, count in layers[-1].items():
            def extend(selected, multiplicity):
                if multiplicity == 0:
                    return
                assert multiplicity > 0
                new_line = 1 << d
                covered = 0
                new_points = []
                for i, mask in enumerate(points):
                    if i in selected:
                        new_points.append(mask | new_line)
                        covered |= mask
                    else:
                        new_points.append(mask)
                for i in range(d):
                    if not (covered >> i) & 1:
                        new_points.append(new_line | (1 << i))
                next_layer[tuple(sorted(new_points))] += count * multiplicity

            # The new line can meet at most two old intersection points.
            # Each such point uses at least two disjoint old line indices.
            used = 0
            for i, mask in enumerate(points):
                disjoint = [j for j, other in enumerate(points) if (mask & other) == 0]
                for j in disjoint:
                    if i < j:
                        extend((i, j), 1)
                        used += 1
                just_i = q + 1 - mask.bit_count() - len(disjoint)
                extend((i,), just_i)
                used += just_i
            extend((), v - d - used)
        assert sum(next_layer.values()) == falling(v, d + 1)
        layers.append(next_layer)
    return layers


def partitions(n, largest=None):
    if n == 0:
        yield ()
        return
    for first in range(min(n, largest or n), 0, -1):
        for rest in partitions(n-first, first):
            yield (first,) + rest


@cache
def relabelings(colors):
    # Lines in equal-size blocks of slots are interchangeable.
    groups = [[i for i, c in enumerate(colors) if c == value] for value in sorted(set(colors))]
    labels = [list(range(len(colors)))]
    for group in groups:
        extended = []
        for label in labels:
            for group_order in permutations(group):
                perm = label.copy()
                for old, new in zip(group, group_order):
                    perm[old] = new
                extended.append(perm)
        labels = extended
    return tuple(tuple(p) for p in labels)


@cache
def relabeled_masks(labels):
    return tuple(sum(1 << label for i, label in enumerate(labels) if mask & (1 << i))
                 for mask in range(1 << len(labels)))


def weighted_subset_count(q, size, points, colors):
    d = len(colors)
    private = [q + 1 - sum((mask >> i) & 1 for mask in points) for i in range(d)]
    outside = q * q + q + 1 - sum(private) - len(points)

    @cache
    def fill(places, line_types):
        if places < 0:
            return 0
        if not line_types:
            return choose(outside, places)
        own, shared, slots = line_types[0]
        total = 0
        for used in range(max(0, 3-shared), min(own, places)+1):
            ways = falling(choose(shared+used, 3), slots)
            if ways:
                total += choose(own, used) * ways * fill(places-used, line_types[1:])
        return total

    hits = [0] * d
    total = 0
    prev = 0
    for j in range(1 << len(points)):
        # Enumerate selected shared points in Gray order, updating only one point.
        selection = j ^ (j >> 1)
        if j:
            toggle = prev ^ selection
            point = points[toggle.bit_length()-1]
            sign = 1 if toggle & selection else -1
            for i in range(d):
                if point & (1 << i):
                    hits[i] += sign
        prev = selection
        if selection.bit_count() <= size:
            types = tuple(sorted(zip(private, hits, colors)))
            total += fill(size-selection.bit_count(), types)
    return total


def plane_moments(q, size, degree=6):
    layers = arrangements(q, degree)
    result = [choose(q*q+q+1, size)]
    for k in range(1, degree+1):
        total = 0
        for colors in partitions(k):
            # Partition the k labeled triple slots according to their supporting line.
            multiplicity = factorial(k) // (prod(factorial(c) for c in colors)
                                          * prod(factorial(v) for v in Counter(colors).values()))
            tuples = layers[len(colors)]
            seen = set()
            for points in tuples:
                if points in seen:
                    continue
                orbit = {tuple(sorted(relabeling[mask] for mask in points))
                         for perm in relabelings(colors)
                         for relabeling in (relabeled_masks(perm),)}
                seen.update(orbit)
                count = sum(tuples.get(key, 0) for key in orbit)
                total += multiplicity * count * weighted_subset_count(q, size, points, colors)
        result.append(total)
    return result


def actual_prime_plane(q):
    coords = [(1, i, j) for i in range(q) for j in range(q)]
    coords += [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    return [sum(1 << j for j, p in enumerate(coords) if sum(x*y for x,y in zip(p,l)) % q == 0)
            for l in coords]


def explicit_moments(q, size):
    lines = actual_prime_plane(q)
    triple_choices = [choose(i, 3) for i in range(q+2)]
    histogram = Counter()
    for p in combinations(range(len(lines)), size):
        subset = sum(1 << a for a in p)
        histogram[sum(triple_choices[(subset & l).bit_count()] for l in lines)] += 1
    return [sum(falling(x,k)*n for x,n in histogram.items()) for k in range(7)]



def long_line_counts():
    """Count the 13-subsets with at least ten points on one line.

    Two such lines cannot occur in one subset. With two exterior points, their
    joining line either meets one of the eleven chosen points or one of the
    two missing points. With three exterior points, their pairwise joining
    lines give one direction on the long line if collinear and three otherwise.
    """
    counts = Counter({286: 157, 220: 157 * 13 * 144})
    for triples, directions in [(166, 11), (165, 2)]:
        counts[triples] = 157 * comb(13, 11) * directions * 12 * comb(12, 2)
    collinear = 156 * comb(12, 3)
    triangles = comb(144, 3) - collinear
    counts[124] += 157 * collinear * comb(12, 9)
    counts[121] += 157 * collinear * comb(12, 10)
    for j in range(4):
        counts[120+j] += 157 * triangles * comb(3, j) * comb(10, 10-j)
    return counts


def check_witness(moments):
    """An integer distribution compatible with the six moments and long-line counts."""
    histogram = {
        9: 21707754173815516,
        16: 742058776547481888,
        17: 1000000402408,
        18: 999997528468,
        19: 1406908305736406033,
        20: 999991347424,
        21: 1000006658148,
        22: 617499131224062794,
        23: 1000000468362,
        27: 596620948891561393,
        43: 8817457137370575,
        59: 178773109986301,
        120: 71124768,
        121: 2489366880,
        122: 9601843680,
        123: 8534972160,
        124: 1185412800,
        165: 19397664,
        166: 106687152,
        220: 293904,
        286: 157,

    }
    assert min(histogram) == 9 and min(histogram.values()) > 0
    assert all(histogram[x] == count for x, count in long_line_counts().items())
    observed = [sum(falling(x, j) * count for x, count in histogram.items())
                for j in range(7)]
    assert observed == moments


if __name__ == '__main__':
    for q in (2, 3, 5):
        assert plane_moments(q, q+1) == explicit_moments(q, q+1)
        print('Explicit projective plane control passed for order', q)
    moments = plane_moments(12, 13)
    check_witness(moments)
    print('Order-12 factorial moments:', moments)
    print('Integer witness verified. Its smallest supported triple count is 9.')
