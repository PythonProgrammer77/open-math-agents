"""Comparisons use integer arithmetic. Floating decimals are display only."""
from collections import namedtuple,defaultdict
from fractions import Fraction
from math import isqrt
import sys
def read(fn):
    with open(fn) as f:
        Row=namedtuple('Row',f.readline().split())
        for line in f:
            n,c,*rest=line.split()
            row=Row(int(n),c,*map(int,rest))
            assert row.M==isqrt(row.n-1) and row.b==row.M//(row.n.bit_length()-1)
            assert row.S==row.A+row.T and row.sq==0
            yield row
cases=list(read(sys.argv[1] if len(sys.argv)>1 else 'cases.out'))
assert len(set(c.n for c in cases))==len(cases)
print("inputs",len(cases),"indices",sum(c.M for c in cases),"nmin",min(c.n for c in cases),"nmax",max(c.n for c in cases))
print("Failures    A=0",sum(c.A==0 for c in cases),"S<=b",sum(c.S<=c.b for c in cases),"T>b",sum(c.T>c.b for c in cases))
for key in ["sq","twin","T","A","S","dup","dupP","dupT","dupPhi","squareProduct"]:
    print("sum",key,sum(getattr(c,key) for c in cases))
def report(cases,k):
    amin=min(cases,key=lambda c:c.A)
    smin=min(cases,key=lambda c:Fraction(c.S,c.b))
    tmax=max(cases,key=lambda c:Fraction(c.T,c.b))
    pmin=min(cases,key=lambda c:Fraction(c.A,c.b))
    print(k,len(cases),f"{amin.A}@{amin.n}",f"{smin.S}/{smin.b}@{smin.n}",f"{tmax.T}/{tmax.b}@{tmax.n}",f"{pmin.A}/{pmin.b}@{pmin.n}")
print("family  cases  min(A)@n  min(S/b)@n  max(T/b)@n  min(A/b)@n")
report(cases,"all")
groups=defaultdict(list)
for c in cases:
    for tag in c.label.split(','):groups[tag].append(c)
for key in sorted(groups):report(groups[key],key)
for j,k in [(15,18),(18,22),(22,26),(26,30),(30,32)]:
    tmp=[c for c in cases if 2**j<=c.n<2**k]
    if tmp:report(tmp,f"2^{j}..2^{k}")
print("extremal rows")
for name,score in [
 ('min S-b',lambda c:c.S-c.b),('min b-T',lambda c:c.b-c.T),
 ('min A',lambda c:c.A),('min A/b',lambda c:Fraction(c.A,c.b)),
 ('min S/b',lambda c:Fraction(c.S,c.b)),('max T/b',lambda c:Fraction(c.T,c.b)),
 ('max T/A',lambda c:Fraction(c.T,c.A)),('max Tcube/A',lambda c:Fraction(c.Tcube,c.A)),
 ('max twin',lambda c:c.twin),('max squareProduct',lambda c:c.squareProduct),
 ('max dupT',lambda c:c.dupT),('max dupP',lambda c:c.dupP),('max dup',lambda c:c.dup),
 ('max maxPhiMult',lambda c:c.maxPhiMult),('max dupPhi/M',lambda c:Fraction(c.dupPhi,c.M)),
 ('max noncoprime/A',lambda c:Fraction(c.noncoprimePrime,c.A))]:
    row=(max if name.startswith('max') else min)(cases,key=score)
    print(name,score(row),row.n,row.label,"A",row.A,"S",row.S,"T",row.T,"b",row.b)
print("variable window   #T>b  #T>=A   peak(T/b)@n  min((A+T)/b)@n")
for fld in ['T101','T105','T110','T125','T150','T','T300','T400','T800','T1600','Tcube']:
    v=lambda c:getattr(c,fld)
    t=max(cases,key=lambda c:Fraction(v(c),c.b))
    s=min(cases,key=lambda c:Fraction(c.A+v(c),c.b))
    print(fld,sum(v(c)>c.b for c in cases),sum(v(c)>=c.A for c in cases),f"{v(t)}/{t.b}@{t.n}",f"{s.A+v(s)}/{s.b}@{s.n}")
