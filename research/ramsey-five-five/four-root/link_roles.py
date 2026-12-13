"""Build the exact relation (order, endpoint degrees, edges) of a marked link.
Input: McKay's complete r35_6.g6 through r35_13.g6, in graph6 format.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys


def graph6(s):
    n = ord(s[0]) - 63
    assert 0 < n <= 62 and len(s) == 1 + (n*(n-1)//2 + 5)//6
    data = [ord(c)-63 for c in s[1:]]
    assert all(0 <= x < 64 for x in data)
    g = [0]*n
    for v in range(n):
        for u in range(v):
            k = v*(v-1)//2 + u
            if (data[k//6] >> (5-k%6)) & 1:
                g[u] |= 1<<v
                g[v] |= 1<<u
    return g


def build(source, dest, start=6):
    rows = defaultdict(set)
    counts = (2,3,7,13,32,71,179,290,313,105,12,1)
    for n, expected in zip(range(2,14), counts):
        if n<start:continue
        file = source / f"r35_{n}.g6"
        raw = file.read_bytes() if file.exists() or n!=2 else b"A?\nA_\n"
        graphs = raw.decode("ascii").splitlines()
        assert len(graphs) == len(set(graphs)) == expected
        for s in graphs:
            g = graph6(s)
            assert len(g) == n
            for q in combinations(range(n), 5):
                assert any(g[a] >> b & 1 for a,b in combinations(q,2))
            deg = [x.bit_count() for x in g]
            for a,b in combinations(range(n),2):
                if g[a] >> b & 1:
                    assert not (g[a] & g[b])
                    rows[(n,*sorted((deg[a],deg[b])))].add(sum(deg)//2)
        print(n,expected,sha256(raw).hexdigest())
    with dest.open("w") as out:
        print("codegree low_tip high_tip link_edges",file=out)
        for (c,a,b),hs in sorted(rows.items()):
            for h in sorted(hs):
                print(c,a,b,h,file=out)


if __name__ == "__main__":
    build(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 6)
