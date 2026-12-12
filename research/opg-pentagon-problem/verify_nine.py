"""Verify the second (3,9)-cage in A. E. Brouwer's catalogue with plain Python.
Source: https://aeb.win.tue.nl/drg/graphs/cages/cage-k3.g9-01.dr
"""
from collections import deque

GRAPH = (
    (6, 50, 57),
    (2, 22, 56),
    (1, 3, 47),
    (2, 4, 23),
    (3, 5, 41),
    (4, 6, 35),
    (0, 5, 7),
    (6, 8, 45),
    (7, 9, 27),
    (8, 10, 39),
    (9, 11, 32),
    (10, 12, 53),
    (11, 13, 28),
    (12, 14, 48),
    (13, 15, 42),
    (14, 16, 27),
    (15, 17, 30),
    (16, 18, 52),
    (17, 19, 46),
    (18, 20, 40),
    (19, 21, 28),
    (20, 22, 34),
    (1, 21, 27),
    (3, 24, 26),
    (23, 25, 51),
    (24, 33, 44),
    (23, 28, 29),
    (8, 15, 22),
    (12, 20, 26),
    (26, 30, 37),
    (16, 29, 31),
    (30, 32, 57),
    (10, 31, 33),
    (25, 32, 34),
    (21, 33, 35),
    (5, 34, 36),
    (35, 37, 54),
    (29, 36, 38),
    (37, 39, 49),
    (9, 38, 40),
    (19, 39, 41),
    (4, 40, 42),
    (14, 41, 43),
    (42, 44, 55),
    (25, 43, 45),
    (7, 44, 46),
    (18, 45, 47),
    (2, 46, 48),
    (13, 47, 49),
    (38, 48, 50),
    (0, 49, 51),
    (24, 50, 52),
    (17, 51, 53),
    (11, 52, 54),
    (36, 53, 55),
    (43, 54, 56),
    (1, 55, 57),
    (0, 31, 56),
)

def girth():
    best = len(GRAPH) + 1
    for root in range(len(GRAPH)):
        distance = {root: 0}
        parent = {root: -1}
        queue = deque([root])
        while queue:
            x = queue.popleft()
            for y in GRAPH[x]:
                if y not in distance:
                    distance[y] = distance[x] + 1
                    parent[y] = x
                    queue.append(y)
                elif y != parent[x]:
                    best = min(best, distance[x] + distance[y] + 1)
    return best


def has_pentagon_coloring():
    all_colors = 31
    support = []
    for mask in range(32):
        possible = 0
        for color in range(5):
            neighbors = (1 << ((color - 1) % 5)) | (1 << ((color + 1) % 5))
            if mask & neighbors:
                possible |= 1 << color
        support.append(possible)

    def search(domains):
        queue = deque(range(len(GRAPH)))
        while queue:
            x = queue.popleft()
            for y in GRAPH[x]:
                allowed = domains[y] & support[domains[x]]
                if allowed == 0:
                    return False
                if allowed != domains[y]:
                    domains[y] = allowed
                    queue.append(y)
        undecided = [x for x, mask in enumerate(domains) if mask.bit_count() > 1]
        if not undecided:
            return True
        x = min(undecided, key=lambda v: domains[v].bit_count())
        for color in range(5):
            if domains[x] & (1 << color):
                branch = domains.copy()
                branch[x] = 1 << color
                if search(branch):
                    return True
        return False

    domains = [all_colors] * len(GRAPH)
    # Every ordered pentagon edge can be rotated and reflected to (0, 1).
    domains[0] = 1
    domains[GRAPH[0][0]] = 2
    return search(domains)


if __name__ == "__main__":
    assert len(GRAPH) == 58
    assert all(x not in row and len(set(row)) == 3 and
               all(0 <= y < len(GRAPH) and x in GRAPH[y] for y in row)
               for x, row in enumerate(GRAPH))
    assert girth() == 9
    assert not has_pentagon_coloring()
    print("Verified: cubic, 58 vertices, girth nine, no pentagon coloring.")
