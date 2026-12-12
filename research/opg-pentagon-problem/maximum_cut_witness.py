"""Verify a cubic C5-colourable graph with a maximum cut whose independent side needs three colours."""
from collections import deque
from random import Random


def bounded_girth(adj, bound, starts=None):
    best = bound + 1
    for root in starts if starts is not None else range(len(adj)):
        depth = {root: 0}
        parent = {root: -1}
        todo = deque([root])
        while todo:
            v = todo.popleft()
            if 2 * depth[v] >= best:
                continue
            for w in adj[v]:
                if w not in depth:
                    depth[w] = depth[v] + 1
                    parent[w] = v
                    todo.append(w)
                elif w != parent[v]:
                    best = min(best, depth[w] + depth[v] + 1)
    return best


def checked_bipartite_graph():
    # Cyclic lifts of K3,3. Translation of sheets is an automorphism.
    m = 79
    rng = Random(530)
    for _ in range(500):
        shifts = [[0] * 3] + [[0, rng.randrange(m), rng.randrange(m)] for _ in range(2)]
        adj = [[] for _ in range(6 * m)]
        for i in range(3):
            for j in range(3):
                for s in range(m):
                    v, w = i * m + s, (j + 3) * m + (s + shifts[i][j]) % m
                    adj[v].append(w)
                    adj[w].append(v)
        if bounded_girth(adj, 9, [a*m for a in range(6)]) > 9:
            print('Bipartite cubic link', len(adj), 'vertices, lift shifts', shifts)
            return adj, m
    raise RuntimeError('No suitable link')


class ColouredGraph:
    def __init__(self):
        self.adj = []
        self.side = []
        self.colour = []

    def vertex(self, side, colour):
        v = len(self.adj)
        self.adj.append([])
        self.side.append(side)
        self.colour.append(colour)
        return v

    def edge(self, v, w):
        assert v != w and w not in self.adj[v]
        self.adj[v].append(w)
        self.adj[w].append(v)


def construct():
    link, m = checked_bipartite_graph()
    # Delete this edge, yielding a cubic bipartite link with two degree-two poles.
    p, q = 0, 3 * m
    link[p].remove(q)
    link[q].remove(p)
    g = ColouredGraph()
    odd_cycles = []
    # The 9-cycle has three length-three paths joining successive junctions.
    # Its explicit pentagon colouring goes around C5 once and backtracks twice.
    ring = [g.vertex(i % 3 == 0, c) for i, c in enumerate((0,1,2,3,4,0,1,0,1))]
    for i in range(9):
        g.edge(ring[i], ring[(i + 1) % 9])
    vertices = list(ring)
    for i in range(3):
        a, b = ring[3*i + 1:3*i + 3]
        s = (g.colour[b] - g.colour[a]) % 5
        assert s in (1,4)
        increments = [-s]*4 + [1,-1,1,-1]
        path, colour = [a], g.colour[a]
        for j, d in enumerate(increments,1):
            colour = (colour + d) % 5
            if j == 8:
                assert colour == g.colour[b]
                v = b
            else:
                v = g.vertex(j % 2 == 1, colour)
                vertices.append(v)
            g.edge(path[-1], v)
            path.append(v)
        odd_cycles.append(path)
    deficient = [v for v in vertices if len(g.adj[v]) == 2]
    # A connected cubic tree has these 24 labelled leaves, with the prescribed sides.
    # Separate each tree edge by a high-girth cubic link. Every vertex deficient
    # in the ring becomes a leaf of this connected scaffold.
    left, right = g.vertex(False, 0), g.vertex(True, 1)
    scaffold = [(left, right)]
    sockets = {False: [right, right], True: [left, left]}
    def expand(side):
        parent = sockets[side].pop()
        centre = g.vertex(side, int(side))
        scaffold.append((parent, centre))
        sockets[not side].extend([centre, centre])
    for _ in range(9):
        expand(False)
        expand(True)
    expand(False)
    expand(False)
    for side in (False, True):
        leaves = [v for v in deficient if g.side[v] == side]
        scaffold.extend(zip(sockets[side], leaves, strict=True))
    # In a bipartite graph, distance from p changes by exactly one on every edge.
    # A path of length >=4 in C5 can connect any specified endpoint colours.
    depth = {p:0}
    todo = deque([p])
    while todo:
        v = todo.popleft()
        for w in link[v]:
            if w not in depth:
                depth[w] = depth[v] + 1
                todo.append(w)
    distance = depth[q]
    assert len(depth) == len(link) and distance >= 9
    for u, v in scaffold:
        assert g.side[u] != g.side[v]
        start, finish = (g.colour[u] + 1) % 5, (g.colour[v] + 1) % 5
        plus = next(i for i in range(distance+1) if (start+2*i-distance)%5 == finish)
        walk = [start]
        for t in range(1, max(depth.values()) + 1):
            step = 1 if t <= plus or (t > distance and (t-distance) % 2) else -1
            walk.append((walk[-1] + step) % 5)
        assert walk[distance] == finish
        offset = len(g.adj)
        for w in range(len(link)):
            g.vertex(not g.side[u] if w < 3*m else g.side[u], walk[depth[w]])
        for i, neighbours in enumerate(link):
            for j in neighbours:
                if i < j:
                    g.edge(offset+i, offset+j)
        g.edge(u, offset+p)
        g.edge(v, offset+q)
    # Edge-disjoint odd cycles give a lower bound on the number of uncut edges.
    packed = set()
    for cycle in odd_cycles:
        assert len(cycle) % 2 == 1 and len(cycle) == len(set(cycle))
        for v, w in zip(cycle, cycle[1:] + cycle[:1]):
            edge = tuple(sorted((v,w)))
            assert w in g.adj[v] and edge not in packed
            packed.add(edge)
    bad = [(v,w) for v in range(len(g.adj)) for w in g.adj[v]
           if v < w and g.side[v] == g.side[w]]
    assert len(bad) == len(odd_cycles) == 3
    # Any optimal cut uses all its uncut edges inside the packed cycles.
    # Deleting their edges leaves a connected graph, forcing the cut up to reversal.
    seen, todo = {0}, deque([0])
    while todo:
        v = todo.popleft()
        for w in g.adj[v]:
            if w not in seen and tuple(sorted((v,w))) not in packed:
                seen.add(w)
                todo.append(w)
    assert len(seen) == len(g.adj)
    assert all(not g.side[v] for v,w in bad)
    assert all(len(adj) == 3 for adj in g.adj)
    assert all((g.colour[v] - g.colour[w]) % 5 in (1,4)
               for v in range(len(g.adj)) for w in g.adj[v])
    assert all(g.side[ring[i]] for i in (0,3,6))
    assert bounded_girth(g.adj, 9) == 9
    n = len(g.adj)
    print('Verified vertices',n,'edges',3*n//2,'girth',9,'unique maximum cut size',3*n//2-len(bad))
    print('Checked a full C5 map, an odd-cycle packing certifying maximal cut size, connected complement of the packing, and three junctions on its independent side.')


if __name__ == '__main__':
    construct()
