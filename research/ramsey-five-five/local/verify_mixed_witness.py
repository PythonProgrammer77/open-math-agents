"""Check the explicit sharpness example by inspecting every five-set."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys


def decode(line):
    n = ord(line[0]) - 63
    data = [ord(d) - 63 for d in line[1:]]
    assert 0 < n <= 62 and len(data) == (n * (n - 1) // 2 + 5) // 6
    assert all(0 <= d < 64 for d in data)
    rows = [set() for _ in range(n)]
    index = 0
    for v in range(n):
        for u in range(v):
            if (data[index // 6] >> (5 - index % 6)) & 1:
                rows[u].add(v)
                rows[v].add(u)
            index += 1
    return rows


def main():
    rows = decode(Path(sys.argv[1]).read_text().strip())
    if len(sys.argv) == 2:
        u, v, expected = 23, 22, 103
    elif len(sys.argv) == 5:
        u, v, expected = map(int, sys.argv[2:])
    else:
        raise SystemExit("usage: verify_mixed_witness.py graph.g6 [root23 root24 triangle-count]")
    assert v in rows[u] and len(rows[u]) == 23 and len(rows[v]) == 24
    triangles = sum(b in rows[a] for a, b in combinations(rows[u], 2))
    assert triangles == expected
    checked = 0
    for subset in combinations(range(len(rows)), 5):
        colors = [b in rows[a] for a, b in combinations(subset, 2)]
        if all(colors) or not any(colors):
            raise ValueError(f"forbidden five-set {subset}")
        checked += 1
    assert checked == comb(len(rows), 5)
    print(f"order {len(rows)}, {checked} five-sets checked, zero forbidden")
    print(f"adjacent vertices {u} and {v} have degrees 23 and 24")
    print(f"triangles at vertex {u}: {triangles}")


if __name__ == "__main__":
    main()
