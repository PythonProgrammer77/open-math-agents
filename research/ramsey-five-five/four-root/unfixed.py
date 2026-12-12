from collections import Counter
from math import comb
from pathlib import Path
here=Path(__file__).resolve().parent
for name in ("frames","regular"):
    lines=(here/(name+".tsv")).read_text().splitlines()
    counts=Counter()
    for line in lines[(name=="regular"):]:
        a=list(map(int,line.split()));degree=a.pop(0) if len(a)==11 else 0
        t,c=a[:4],a[4:]
        cells={15^(1<<i):t[i]-1 for i in range(4)}
        for j,mask in enumerate([3,5,9,6,10,12]):
            cells[mask]=c[j]-sum(t[i] for i in range(4) if not (1<<i)&mask)
        fixed=sum(comb(n,2) if i==j else n*m for i,n in cells.items() for j,m in cells.items()
                  if i<=j and (i&j).bit_count()>=2)
        counts[degree,741-fixed]+=1
    with (here/(name+"-unfixed.tsv")).open("w") as out:
        print("degree unfixed_pairs populations_or_frames",file=out)
        for (d,k),n in sorted(counts.items()):print(d,k,n,file=out)
