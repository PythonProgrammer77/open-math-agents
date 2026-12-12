"""Merge independent population exclusions by record ID, reporting overlaps."""
from collections import Counter
from pathlib import Path
import csv
import lzma
import sys
base=Path(__file__).resolve().parent
source=Path(sys.argv[1]) if len(sys.argv)>1 else base/"inner-audited.tsv.xz"
audit=lzma.open(source,"rt").read().splitlines()
counts=Counter()
rows=(base/"propagation.tsv").read_text().splitlines()[1:]
second=(base/"cell-propagation.tsv").read_text().splitlines()[1:]
pop=(base/"regular.tsv").read_text().splitlines()[1:]
assert len(rows)==len(second)==len(audit)==len(pop)==13867
with (base/"combined.tsv").open("w") as out:
    print("record degree crossing_blocks shared_triple_cells excluded",file=out)
    for i,(x,y,w,line) in enumerate(zip(rows,second,audit,pop),1):
        fields=list(map(int,x.split()));target=list(map(int,line.split()))
        assert fields[:-1]==target and list(map(int,y.split()))[:-1]==target
        first=fields[-1]<0;local=int(y.split()[-1])<0
        assert first==local
        index,d,status,*_=w.split()
        assert int(index)==i and int(d)==target[0] and status in ("UNSAT","WITNESS")
        second_cut=status=="UNSAT"
        print(i,d,int(first),int(second_cut),int(first or second_cut),file=out)
        counts[int(d),first,second_cut]+=1
print("degree propagation_only matrix_only both unresolved total")
for d in [20,22]:
    bins=[counts[d,True,False],counts[d,False,True],counts[d,True,True],counts[d,False,False]]
    print(d,*bins,sum(bins))
