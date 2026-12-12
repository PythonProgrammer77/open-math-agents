"""Pointed catalog pairs for adjacent vertices with eight full-degree neighbors."""
from collections import Counter
from itertools import combinations_with_replacement
import argparse
import json
from pathlib import Path


def decode(raw):
    size = raw[0] - 63
    rows = [0] * size
    index = 0
    for v in range(size):
        for u in range(v):
            if (raw[1 + index // 6] - 63) & (32 >> (index % 6)):
                rows[v] |= 1 << u
                rows[u] |= 1 << v
            index += 1
    return tuple(rows)


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def induce(rows, vertices):
    return tuple(sum(1 << j for j,w in enumerate(vertices) if rows[v] >> w & 1)
                 for v in vertices)


def colors(rows, initial):
    # Refinement yields definitions independent of the input labels.
    result = tuple(initial)
    for _ in rows:
        keys = [(result[v], tuple(sorted(result[w] for w in positions(adj))))
                for v,adj in enumerate(rows)]
        palette = {key:i for i,key in enumerate(sorted(set(keys)))}
        next_values = tuple(palette[key] for key in keys)
        if next_values == result:
            break
        result = next_values
    return result


def isomorphisms(a, b, ca, cb):
    # Refine both structures simultaneously to keep the colour names equal.
    n = len(a)
    ca, cb = list(ca), list(cb)
    for _ in range(n):
        ka = [(ca[v],tuple(sorted(ca[u] for u in positions(a[v])))) for v in range(n)]
        kb = [(cb[v],tuple(sorted(cb[u] for u in positions(b[v])))) for v in range(n)]
        palette = {key:i for i,key in enumerate(sorted(set(ka + kb)))}
        if Counter(ka) != Counter(kb):
            return
        da, db = [palette[key] for key in ka], [palette[key] for key in kb]
        if da == ca and db == cb:
            break
        ca, cb = da, db
    domains = [sum(1<<u for u in range(n) if cb[u] == ca[v]) for v in range(n)]
    mapping = [-1]*n

    def rec(waiting, used):
        if not waiting:
            yield tuple(mapping)
            return
        best, choices = -1, 0
        for v in positions(waiting):
            current = domains[v] & ~used
            for w in positions(((1<<n)-1) ^ waiting):
                current &= b[mapping[w]] if a[v]>>w & 1 else ~b[mapping[w]]
            if not current:
                return
            if best < 0 or current.bit_count() < choices.bit_count():
                best, choices = v,current
        for u in positions(choices):
            mapping[best] = u
            yield from rec(waiting ^ (1<<best), used | (1<<u))
        mapping[best] = -1

    yield from rec((1<<n)-1, 0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--unmarked', action='store_true')
    parser.add_argument('--donors',type=Path,default=Path("hottest.tsv"))
    parser.add_argument('--prefix',default=None)
    args = parser.parse_args()
    records=[line.split() for line in args.donors.read_bytes().splitlines()]
    graphs = {int(record[0]):decode(record[-1]) for record in records}
    pointed = {}
    for i,rows in graphs.items():
        high = {v for v,adj in enumerate(rows) if adj.bit_count() >= 12}
        assert high
        auts = list(isomorphisms(rows,rows,[0]*24,[0]*24))
        print("donor",i,"high",sorted(high),"automorphisms",len(auts))
        for p in sorted(high):
            if p!=min(aut[p] for aut in auts):
                continue
            core = tuple(positions(rows[p]))
            stabilizers = {tuple(core.index(aut[v]) for v in core)
                           for aut in auts if aut[p] == p}
            marked = tuple(v in high and not args.unmarked for v in core)
            pointed[i,p] = (induce(rows, core), marked, stabilizers)
    cases = []
    alignments = 0
    for (i,p), (j,q) in combinations_with_replacement(pointed,2):
        a,ma,sa = pointed[i,p]
        b,mb,sb = pointed[j,q]
        if len(a) != len(b):
            continue
        mappings = set(isomorphisms(a,b,ma,mb))
        alignments += len(mappings)
        while mappings:
            mapping = min(mappings)
            cases.append([i,p,j,q,list(mapping)])
            for f in sa:
                for g in sb:
                    mappings.discard(tuple(g[mapping[v]] for v in f))
    print("pointed classes",len(pointed),"marked alignments",alignments,"orbits",len(cases))
    prefix = args.prefix or ("hot-unmarked-" if args.unmarked else "hot-")
    name = prefix+"cases.json"
    Path(name).write_text(json.dumps(cases, separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
