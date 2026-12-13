"""Recompute separately colored triangle budgets on the explicitly retained histograms."""
from collections import Counter
from pathlib import Path
import argparse
MAX=(90,96,100,105,110)

def sites(n,degree):
    return n[1]+(n[0] if degree==19 else 0)

def incoming(n,separate):
    regular=n[3] if not separate or n[3]>=2 else 0
    return 4*n[4]+2*regular

def fill_slots(n):
    for k in range(n[0]+n[1],-1,-1):
        if not k:return 0
        if k>incoming(n,True):continue
        for low in range(max(0,k-n[1]),min(n[0],k)+1):
            chosen=(low,k-low,0,0,0)
            degrees=[]
            for d,count,centers in zip(range(19,24),n,chosen):
                slots=(count-centers)*min(4,k)+centers*min(4,k-1)
                degrees.extend([d]*slots)
            if len(degrees)>=4*k and sum(degrees[-4*k:])>=86*k:return k

def ceilings(n):return sum(num*v for num,v in zip(n,MAX))

def test(n,include,distinct):
    total=(n[2]-11*(n[0]+n[4]))//2
    assert 2*total==n[2]-11*(n[0]+n[4])
    low=[max(0,sites(row,include)-(fill_slots(row) if distinct==2 else incoming(row,distinct))) for row in (n,n[::-1])]
    return [r for r in range(low[0],total-low[1]+1) if (ceilings(n)-r)%3==0 and (ceilings(n[::-1])-total+r)%3==0]

def read(path):
    from hashlib import sha256
    assert sha256(Path(path).read_bytes()).hexdigest()=='442510b90c246ab2a728b9ae04cd48a4ecef2c4bdf27f9e746f91857811d2da3'
    data=[]
    with Path(path).open() as f:
        header=next(f)
        for l in f:
            fields=l.split()
            if fields[-1]=='OPEN':data.append(tuple(map(int,fields[:5])))
    assert len(data)==445
    return data

def main():
    cli=argparse.ArgumentParser();cli.add_argument('frontier');cli.add_argument('--output',type=Path);a=cli.parse_args();data=read(a.frontier)
    modes=((20,False),(20,True),(19,False),(19,True),(19,2));counts={z:Counter() for z in modes}
    out=a.output.open('w') if a.output else None
    if out:print('n19 n20 n21 n22 n23 d20 d20_distinct d19_20 both_distinct both_full_slots',file=out)
    for n in data:
        result=[test(n,*z) for z in modes]
        for z,r in zip(modes,result):
            if r:counts[z][n[0]+n[4]]+=1
        if out:print(*n,*(','.join(map(str,v)) or '-' for v in result),file=out)
    if out:out.close()
    for z,c in counts.items():print(z,sum(c.values()),tuple(c[i] for i in range(4)))
if __name__=='__main__':main()
