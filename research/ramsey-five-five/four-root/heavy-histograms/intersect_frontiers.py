"""Join the two independently checked refinements of the 321-row frontier."""
from collections import Counter
from pathlib import Path
import argparse

def load(path):
    rows=[r.split() for r in path.read_text().splitlines()[1:]]
    d={tuple(map(int,r[:5])):(r[5],r[6]) for r in rows}
    assert len(rows)==321==len(d)
    return d
def main():
    cli=argparse.ArgumentParser();cli.add_argument('integer',type=Path);cli.add_argument('book',type=Path);cli.add_argument('--output',type=Path);a=cli.parse_args()
    inte=load(a.integer);book=load(a.book);assert inte.keys()==book.keys()
    counts=Counter();closed=Counter();f=a.output.open('w') if a.output else None
    if f:print('n19 n20 n21 n22 n23 integer book status',file=f)
    for n in sorted(inte):
        i,r0=inte[n];b,r1=book[n];assert i in ('EXCLUDED','INTEGER_MODEL') and b in ('EXCLUDED','OPEN')
        keep=i!='EXCLUDED' and b!='EXCLUDED'
        if keep:counts[n[0]+n[4]]+=1
        else:closed[i=='EXCLUDED',b=='EXCLUDED']+=1
        if f:print(*n,i,b,'OPEN' if keep else 'EXCLUDED',file=f)
    if f:f.close()
    print(sum(counts.values()),'histograms remain after both tests;',dict(sorted(counts.items())))
    print('Exclusions (integer stage, book stage):',dict(sorted(closed.items())))
if __name__=='__main__':main()
