"""Check that the seven-cycles of the McGee graph span its binary cycle space."""

def mcgee_graph():
    offsets = (12, 7, -7)
    return [
        {(v - 1) % 24, (v + 1) % 24, (v + offsets[v % 3]) % 24}
        for v in range(24)
    ]


def seven_cycles(graph, edge_index):
    masks = set()

    def extend(root, path, used_edges):
        last = path[-1]
        if len(path) == 7:
            if root in graph[last]:
                closing_edge = edge_index[tuple(sorted((root, last)))]
                masks.add(used_edges | (1 << closing_edge))
            return
        for vertex in graph[last]:
            if vertex > root and vertex not in path:
                edge = edge_index[tuple(sorted((last, vertex)))]
                extend(root, path + [vertex], used_edges | (1 << edge))

    for vertex in range(len(graph)):
        extend(vertex, [vertex], 0)
    return masks


def binary_rank(vectors):
    pivots = {}
    for row in sorted(vectors):
        while row:
            leading = row.bit_length() - 1
            if leading not in pivots:
                pivots[leading] = row
                break
            row ^= pivots[leading]
    return len(pivots)


if __name__ == "__main__":
    graph = mcgee_graph()
    assert all((v + 1) % 24 in graph[v] for v in range(24))  # A spanning cycle.
    edges = [(v, w) for v, neighbors in enumerate(graph) for w in sorted(neighbors) if v < w]
    cycles = seven_cycles(graph, {edge: i for i, edge in enumerate(edges)})
    rank = binary_rank(cycles)
    dimension = len(edges) - len(graph) + 1
    assert len(cycles) == 32 and rank == dimension == 13
    print(f"{len(cycles)} distinct seven-cycles, binary rank {rank}, cycle-space dimension {dimension}.")
