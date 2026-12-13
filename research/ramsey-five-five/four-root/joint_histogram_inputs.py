"""Intersect independent integer receiver bounds and global colored star dual certificates."""
from collections import Counter
import json
from pathlib import Path
import argparse

def tab(path):
    return {tuple(map(int,q[:5])):q[5:] for line in path.read_text().splitlines()[1:] if (q:=line.split())}

def run(root,other):
    before=tab(root/'receiver-survivors.tsv')
    slots=tab(other/'residues.tsv')
    star=tab(other/'star-populations.tsv')
    cert=json.loads((other/'joint-certificates.json').read_text())
    counts=Counter()
    print('n19 n20 n21 n22 n23 red_edges total_deficit red_deficits')
    for n,(m,L,red) in before.items():
        if star[n][-1]=='-' or slots[n][-1]=='-':continue
        candidates=list(map(int,star[n][-1].split(',')))
        docs=cert[','.join(map(str,n))]
        blocked={r for r,doc in zip(candidates,docs) if doc[0]=='dual'}
        keep=set(candidates)-blocked
        keep.intersection_update(map(int,slots[n][-1].split(',')),map(int,red.split(',')))
        if keep:
            print(*n,m,L,','.join(map(str,sorted(keep))))
            counts[n[0]+n[4]]+=1
    import sys
    print(sum(counts.values()),'canonical histograms; far count',sorted(counts.items()),file=sys.stderr)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('heavy_histograms',type=Path);a=p.parse_args()
    run(Path(__file__).resolve().parent,a.heavy_histograms)
