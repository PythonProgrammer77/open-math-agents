"""Pareto-minimal joint blue-neighbor loads of the two marked independent sets in each red link."""
from collections import defaultdict
from pathlib import Path
from itertools import permutations
from hashlib import sha256
import argparse
from link_roles import graph6

def make(catalog,sums):
    flags=defaultdict(set)
    for line in sums.read_text().splitlines():
        n,count,digest=line.split();n=int(n)
        f=catalog/f'r35_{n}.g6'
        raw=(b'A?\nA_\n' if n==2 and not f.exists() else f.read_bytes())
        assert sha256(raw).hexdigest()==digest and len(raw.splitlines())==int(count)
        for s in raw.decode().splitlines():
            graph=graph6(s);adjacent_to_all=[]
            for v in range(n):
                q=graph[v]
                covered=q
                for w in range(n):
                    if q>>w&1:covered|=graph[w]
                adjacent_to_all.append(n-covered.bit_count())
            for a,b in permutations(range(n),2):
                if graph[a]>>b&1:
                    flags[n,graph[a].bit_count(),graph[b].bit_count()].add((adjacent_to_all[a],adjacent_to_all[b]))
    for (c,a,b),opts in sorted(flags.items()):
        for i,j in sorted(opts):
            if not any((x,y)!=(i,j) and x<=i and y<=j for x,y in opts):
                print(c,a,b,i,j)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('catalog',type=Path);z=ap.parse_args()
    make(z.catalog,Path(__file__).with_name('matching-catalog-check.txt'))
