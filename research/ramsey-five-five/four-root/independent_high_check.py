"""Independent, standard-library graph6 census for degree-10+ vertices.

The whole encoded edge set is one integer. Its intersections with fixed
incident-edge masks give degrees. A second whole-graph mask counts edges
with both endpoints heavy. --critical checks the published 24-vertex file.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import sys


CRITICAL_HASH = '83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0'
SOURCE = 'https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6'


@lru_cache(None)
def masks(n):
    valid_bits = n*(n-1)//2
    padded = 6*((valid_bits+5)//6)
    inc = [0]*n
    to = [[0]*n for _ in range(n)]
    for j in range(1,n):
        for i in range(j):
            bit = 1 << (padded-1-j*(j-1)//2-i)
            inc[i] |= bit
            inc[j] |= bit
            to[j][i] = bit
    tables = []
    for j in range(n):
        chunks = []
        for offset in range(0,n,8):
            table = [0]*256
            for s in range(1,256):
                low = s & -s
                i = offset + low.bit_length()-1
                table[s] = table[s-low] | (to[j][i] if i<n else 0)
            chunks.append(table)
        tables.append(chunks)
    return inc,tables


def scan(stream):
    all_rows = Counter()
    independent = defaultdict(Counter)
    minima = {}
    minima_count = Counter()
    digest = hashlib.sha256()
    for raw in stream:
        digest.update(raw)
        line = raw.rstrip(b'\r\n')
        n = line[0]-63
        assert 17 <= n <= 24 and len(line) == 1+(n*(n-1)//2+5)//6
        value = 0
        for char in line[1:]:
            value = (value << 6) | (char-63)
        inc,tables = masks(n)
        heavy = [j for j, star in enumerate(inc) if (value & star).bit_count() >= 10]
        hmask = sum(1 << j for j in heavy)
        chunks = [(hmask >> o) & 255 for o in range(0,n,8)]
        hh_bits = 0
        for v in heavy:
            for tab,chunk in zip(tables[v],chunks):
                hh_bits |= tab[chunk]
        conflicts = (value & hh_bits).bit_count()
        all_rows[n] += 1
        if conflicts == 0:
            independent[n][value.bit_count()] += 1
        if n not in minima or conflicts < minima[n]:
            minima[n] = conflicts
            minima_count[n] = 0
        if conflicts == minima[n]:
            minima_count[n] += 1
    return all_rows,independent,minima,minima_count,digest.hexdigest()


def main():
    p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('--critical',action='store_true')
    args=p.parse_args()
    stream=sys.stdin.buffer if args.input=='-' else Path(args.input).open('rb')
    total,indep,mins,attain,digest=scan(stream)
    for n,count in sorted(total.items()):
        print('n',n,'total',count,'minimum edges within degree-10+ vertices',mins[n],
              'attained',attain[n],'independent by edges',dict(sorted(indep[n].items())))
    print('sha256',digest)
    if args.critical:
        assert digest==CRITICAL_HASH and total=={24:352366} and not indep[24] and mins[24]>0


if __name__=='__main__':main()
