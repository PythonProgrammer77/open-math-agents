from fractions import Fraction
from itertools import combinations
from pathlib import Path
pairs=list(combinations(range(4),2))
numb=43
source=Path('regular.tsv').read_text().splitlines()[numb]
d,*data=map(int,source.split());t=data[:4];c=data[4:];G=[];offset=0
for count in t:G.append(list(range(offset,offset+count-1)));offset+=count-1
options={}
for line in Path('link-matrices.tsv').read_text().splitlines():
    order,a,b,m,emin,emax=map(int,line.split())
    options[order,a,b,m]=Fraction(2*order-19,emin if order>=10 else emax)
allowed=marked=no_blue=both=0;best=None;unrestricted=None
shape=[[(x,y) for x in G[a] for y in G[b]] for a,b in pairs]
slots=sum(map(len,shape));assert slots==11 and offset==6
for word in range(1<<slots):
    chosen=[];red=set();s=0;score=Fraction()
    for h,((a,b),field) in enumerate(zip(pairs,shape)):
        w=word>>s & ((1<<len(field))-1);s+=len(field);chosen.append(w)
        other=tuple(sorted(set(range(4))-{a,b}));key=(c[pairs.index(other)],t[a],t[b],w)
        if key not in options:break
        score+=options[key]
        red.update(e for i,e in enumerate(field) if w>>i&1)
    else:
        allowed+=1
        if unrestricted is None or score>unrestricted:unrestricted=score
        high=score>=Fraction(129,2881);marked+=high
        ok=all(any(e in red for e in combinations(s,2)) for s in combinations(range(offset),5))
        no_blue+=ok;both+=high and ok
        if ok and (best is None or score>best):best=score
print('source row',numb,'red degree',d,'t',t,'codegrees',c)
print('unrestricted binary matrices',1<<slots,'catalog-compatible',allowed,'catalog+weight',marked,'catalog+blue-free',no_blue,'all constraints',both)
print('best independent-link upper bound',unrestricted,'best blue-free compatible score',best,'threshold',Fraction(129,2881))
