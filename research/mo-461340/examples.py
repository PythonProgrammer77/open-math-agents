"""Exact top-bottom crossing counts by number of occupied sites. Standard Python.
Call crossing_counts(height, width, diagonal=True) for king moves.
"""
from collections import defaultdict
from math import comb


def runs(mask):
    # Maximal horizontal runs, each represented by its own bit mask.
    out = []
    while mask:
        low = mask & -mask
        block = ((mask+low)^mask) & mask
        out.append(block)
        mask ^= block
    return tuple(out)


def advance(state, blocks):
    """Each entry of state is the next-row neighborhood of an old component.
    Index zero belongs to the wired top. Other entries can overlap."""
    groups = list(blocks)
    top = 0
    for j, neighbors in enumerate(state):
        hit = 0
        untouched = []
        for g in groups:
            if g & neighbors:
                hit |= g
            else:
                untouched.append(g)
        if j == 0:
            if not hit:
                return None
            top = hit
        if hit:
            groups = untouched+[hit]
            if hit & top:
                top = hit
    return top,tuple(g for g in groups if g != top)


def crossing_counts(height, width, diagonal=True):
    assert height >= 1 and width >= 1
    full = (1 << width)-1
    def expand(g):
        return ((g << 1 | g | g >> 1) & full) if diagonal else g
    # Evaluate the generating polynomial at B=2^(area+1). No carries.
    digit = height*width+1
    choices = [(runs(mask),mask.bit_count()*digit) for mask in range(1,full+1)]
    transitions = {}
    ways = {(full,):1}
    for _ in range(height):
        nxt = defaultdict(int)
        for state,weight in ways.items():
            if state not in transitions:
                edges = defaultdict(int)
                for blocks,shift in choices:
                    if state[0] & sum(blocks) == 0:
                        continue
                    top,others = advance(state,blocks)
                    key = (expand(top),)+tuple(sorted(map(expand,others)))
                    edges[key] += 1 << shift
                transitions[state] = tuple(edges.items())
            for dest,factor in transitions[state]:
                nxt[dest] += weight*factor
        ways = nxt
    result = sum(ways.values())
    return [(result >> (i*digit)) & ((1<<digit)-1) for i in range(digit)]


def brute(n):
    """Independent flood fill on every coloring, including upward edges."""
    count = [0]*(n*n+1)
    for mask in range(1<<(n*n)):
        todo = {i for i in range(n) if mask>>i&1}
        seen = set(todo)
        while todo:
            i = todo.pop()
            r,c = divmod(i,n)
            if r == n-1:
                count[mask.bit_count()] += 1
                break
            for u in range(max(0,r-1), min(n,r+2)):
                for v in range(max(0,c-1), min(n,c+2)):
                    j = n*u+v
                    if (mask>>j&1) and j not in seen:
                        todo.add(j)
                        seen.add(j)
    return count


if __name__ == '__main__':
    for n in range(1,11):
        row = crossing_counts(n,n)
        if n<=4:
            assert row == brute(n)
        if n<=8:
            side = crossing_counts(n,n,False)
            assert all(x+y == comb(n*n,k) for k,(x,y) in enumerate(zip(row,side[::-1])))
        print(n, *row, flush=True)
