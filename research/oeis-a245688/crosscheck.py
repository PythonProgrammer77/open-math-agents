"""Independently check every modular survivor and compare against an exact small box."""
from pathlib import Path
from math import isqrt
here=Path(__file__).parent
for name,kind in [('survivors-1b.tsv','pair'),('gap-survivors-1b.tsv','gap')]:
    surviving=set(tuple(map(int,line.split())) for line in (here/name).read_text().splitlines())
    maximum=max([120]+[k for i,j,k in surviving])
    if maximum>20000: raise ValueError("Use fast-doubling for large survivors")
    fib=[0,1]
    luc=[2,1]
    for _ in range(maximum+3):
        fib.append(sum(fib[-2:]))
        luc.append(sum(luc[-2:]))
    expected=set()
    for k in range(5,121):
        for j in range(4,k):
            for i in range(3,j):
                if kind=='gap' and (i,k-j)==(5,2): continue
                v=fib[i]*fib[j]*fib[k]-1
                if isqrt(v)**2==v:expected.add((i,j,k))
    actual={t for t in surviving if t[2]<=120 and isqrt(fib[t[0]]*fib[t[1]]*fib[t[2]]-1)**2==fib[t[0]]*fib[t[1]]*fib[t[2]]-1}
    assert actual==expected,(kind,len(actual),len(expected))
    counts=dict(lucas=0,exception=0,not_square=0,new=0)
    for i,j,k in sorted(surviving):
        n2=fib[i]*fib[j]*fib[k]-1;n=isqrt(n2)
        label='not_square' if n*n!=n2 else 'exception' if n in (99,15075) else 'lucas' if n in luc[::2] else 'new'
        counts[label]+=1
        if label=='new':print(i,j,k,n)
    print(kind,'survivors',len(surviving),'max index',max(t[2] for t in surviving),'brute-force control triples through 120',len(expected),counts)
