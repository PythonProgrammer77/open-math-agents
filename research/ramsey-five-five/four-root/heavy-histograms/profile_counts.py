from itertools import product
from math import comb
from functools import lru_cache
from star_budget import PATTERNS,MAX,cap

def profiles_for(n):
    m=sum(z*(19+i) for i,z in enumerate(n))//2;L=(n[2]-11*(n[0]+n[4]))//2;out=[]
    for i,n0 in enumerate(n):
        if not n0:continue
        d=19+i;av=tuple(z-(i==j) for j,z in enumerate(n));ab=[(p,cap(i,p)) for p in PATTERNS if all(a<=b for a,b in zip(p,av))]
        bb=[(p,cap(4-i,p[::-1])) for p in PATTERNS if all(a<=b for a,b in zip(p,av))]
        for tiny in product(*(range(min(x,d)+1) for x in av[:-1])):
            rem=d-sum(tiny)
            if not 0<=rem<=av[-1]:continue
            r=tiny+(rem,);b=tuple(x-y for x,y in zip(av,r));t=comb(42-d,2)-m+sum((19+j)*x for j,x in enumerate(r))
            if not MAX[i]+MAX[4-i]-L<=t<=MAX[i]+MAX[4-i]:continue
            pa=[(p,z) for p,z in ab if all(x<=y for x,y in zip(p,r))];pb=[(p,z) for p,z in bb if all(x<=y for x,y in zip(p,b))]
            l=max(z for p,z in pa);h=max(z for p,z in pb)
            if l+h<t:continue
            pa=[(p,z) for p,z in pa if z>=t-h];pb=[(p,z) for p,z in pb if z>=t-l]
            out.append((i,r,b,t,pa,pb))
    return out
if __name__=='__main__':
    from pathlib import Path
    counts=[]
    for s in Path('heavy-histograms/joint-populations.tsv').read_text().splitlines()[1:]:
        z=s.split()
        if z[-2]!='OPEN':continue
        n=tuple(map(int,z[:5]));arr=profiles_for(n);counts.append((sum(1+len(x[-1])+len(x[-2]) for x in arr),len(arr),n))
    print(len(counts),sum(v for v,_,_ in counts),sorted(counts)[-6:])
