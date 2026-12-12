"""Verify a strip of pentagons whose three marked vertices must share a color."""

from collections import deque
from itertools import combinations, product


def adjacent_colors(first, second):
    return (first - second) % 5 in (1, 4)


def distances(graph, source):
    result = {source: 0}
    queue = deque([source])
    while queue:
        vertex = queue.popleft()
        for neighbor in graph[vertex]:
            if neighbor not in result:
                result[neighbor] = result[vertex] + 1
                queue.append(neighbor)
    return result


def has_cycle_from(graph, start, vertex, remaining, visited):
    if remaining == 1:
        return start in graph[vertex]
    return any(
        has_cycle_from(graph, start, neighbor, remaining - 1, visited | {neighbor})
        for neighbor in graph[vertex] - visited
    )


def verify(gap=50):
    assert gap > 0 and gap % 5 == 0
    face_colorings = [
        colors for colors in product(range(5), repeat=5)
        if all(adjacent_colors(colors[i], colors[(i + 1) % 5]) for i in range(5))
    ]
    # Each directed, colored edge determines the entire pentagon.
    assert len(face_colorings) == len({colors[:2] for colors in face_colorings}) == 10

    graph = [{1}, {0}]
    colors = [0, 1]
    ports = []
    first, second = 0, 1
    faces = 2 * gap + 1
    for i in range(faces):
        color = colors[first]
        assert colors[second] == (color + 1) % 5
        x, y, z = range(len(graph), len(graph) + 3)
        graph.extend([set(), set(), set()])
        colors.extend((color - delta) % 5 for delta in (1, 2, 3))
        path = (first, x, y, z, second)
        for a, b in zip(path, path[1:]):
            graph[a].add(b)
            graph[b].add(a)
        if i in (0, gap, 2 * gap):
            ports.append(z)
        first, second = y, x

    assert all(len(neighbors) in (2, 3) for neighbors in graph)
    assert all(len(graph[port]) == 2 for port in ports)
    assert all(adjacent_colors(colors[a], colors[b]) for a, adj in enumerate(graph) for b in adj)
    assert len({colors[port] for port in ports}) == 1
    port_distances = [distances(graph, a)[b] for a, b in combinations(ports, 2)]
    assert min(port_distances) >= gap - 1
    assert not any(
        has_cycle_from(graph, root, root, length, {root})
        for root in range(len(graph)) for length in (3, 4)
    )
    print(f"{faces} pentagons, {len(graph)} vertices, terminal distances {port_distances}, "
          f"girth 5, common terminal color {colors[ports[0]]} in the displayed coloring")


if __name__ == "__main__":
    verify()
