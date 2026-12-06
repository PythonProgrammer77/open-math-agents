from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from random import Random
import subprocess

def step(s):
    return ''.join(sorted(str(int(s) + int(s[::-1])))).lstrip('0')

def word(a, fringe, length):
    return ''.join(sorted(fringe + a * (length - len(fringe))))

def edge(a, fringe, length, extra):
    s = step(word(a, fringe, length))
    t = step(word(a, fringe, length + extra))
    extra_digits = Counter(t)
    extra_digits.subtract(s)
    assert all(n in (0, extra) for n in extra_digits.values())
    (b,) = [d for d, n in extra_digits.items() if n == extra]
    assert int(b) == (2*int(a)-1) % 9 + 1
    return (b, s.replace(b, '')), len(s) - length

def graph(bound):
    all_digits = '123456789'
    edges = {}
    exits = 0
    for a in all_digits:
        for f in range(bound + 1):
            for tail in combinations_with_replacement(all_digits.replace(a, ''), f):
                u = (a, ''.join(tail))
                v, delta = edge(*u, 2*bound+2, 1)
                if len(v[1]) > bound:
                    exits += 1
                    v = None
                edges[u] = (v, delta)
    assert len(edges) == 9 * comb(bound+8, 8)
    finished = set()
    cycles = Counter()
    growing = []
    for start in edges:
        state, time, drift = start, 0, 0
        trail = {}
        while state is not None and state not in finished and state not in trail:
            trail[state] = (time, drift)
            state, change = edges[state]
            drift += change
            time += 1
        if state in trail:
            t, d = trail[state]
            cycles[(time-t, drift-d)] += 1
            if drift > d:
                growing.append({u for u, (k, _) in trail.items() if k >= t})
        finished.update(trail)
    assert growing == [{('3', '124444'), ('6', '557777')}]
    pos = sum(n for (_, delta), n in cycles.items() if delta > 0)
    neg = sum(n for (_, delta), n in cycles.items() if delta < 0)
    zero = sum(n for (_, delta), n in cycles.items() if delta == 0)
    expected = f'fringe_bound={bound} vertices={len(edges)} exit_edges={exits} positive_cycles={pos} zero_cycles={zero} negative_cycles={neg}'
    graph_binary = Path(__file__).resolve().parent / 'fringe_graph'
    assert subprocess.check_output([str(graph_binary), str(bound)], text=True).splitlines()[-1] == expected
    print('Independent integer-addition graph:', expected)

graph(8)
rng = Random(164338)
for _ in range(12000):
    a = rng.choice('123456789')
    tail = ''.join(sorted(rng.choices('123456789'.replace(a,''), k=rng.randrange(25))))
    start = 50
    v, delta = edge(a, tail, start, 1)
    assert edge(a, tail, start+rng.randrange(100), rng.randrange(1, 65)) == (v, delta)
print('12,000 independently sampled edges preserve their other digits and length increments at larger core sizes.')

for _ in range(2000):
    u, v, w = rng.randrange(6), rng.randrange(6), rng.randrange(2, 8)
    f = u + v + w
    r = 3*f - 1 + rng.randrange(20)
    start = '6'*r + '7'*u + '8'*v + '9'*w
    first = '1' + '3'*(r-f) + '4'*(2*u) + '5'*(2*v+1) + '6'*(2*w-1)
    second = '6'*(r-3*f+1) + '7'*(4*u+2) + '8'*(4*v+2) + '9'*(4*w-4)
    assert step(start) == first and step(first) == second
for m in range(1,6):
    s = '6'*(2*4**m) + '99'
    for _ in range(m):
        t = step(step(s))
        assert len(t) == len(s) + 1 and sum(map(int, t)) % 3 == 0
        s = t
print('The two-step formulas agree with 2,000 exact additions and all initial pairs for m = 1 through 5.')
