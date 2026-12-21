"""Test adjacent four-axis charts and their matching signs on ten genuine field planes."""
from itertools import combinations,product
from pathlib import Path
from math import comb
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Enumerators'))
from PositiveControls import FIELDS,plane


def elements(mask):
    while mask:
        b=mask&-mask;mask ^= b;yield b.bit_length()-1


def parity(permutation):
    return sum(a>b for a,b in combinations(permutation,2))%2


def run(q):
    lines=plane(q)
    a,b,c=lines[0],lines[q*q],lines[-1]
    axes=[a,b,c]
    points=[list(elements(s&~(t|u))) for s,t,u in ((a,b,c),(b,c,a),(c,a,b))]
    n=q-1
    assert all(len(g)==n for g in points)
    square=[[None]*n for _ in range(n)]
    origins={}
    for line in lines:
        hit=[next((j for j,x in enumerate(t) if (line>>x)&1),None) for t in points]
        if None not in hit:
            i,j,k=hit;square[i][j]=k;origins[i,j]=line
    assert all(sorted(r)==list(range(n)) for r in square+list(zip(*square)))
    odd=0;fix=0
    for i,j in product(range(n),repeat=2):
        val=square[i][j]
        inv=[s.index(val) for s in square]
        # Around A->B->C->A: fixed symbol, fixed row, inverse fixed column.
        read=[s[j] for s in square]
        h=[read.index(square[i][u]) for u in inv]
        assert h[i]==i
        odd+=parity(h);fix+=sum(k==t for k,t in enumerate(h))-1
        m=origins[i,j]
        allaxes=[a,b,c,m]
        private=[]
        for index,line in enumerate(allaxes):
            other=0
            for z,t in enumerate(allaxes):
                if z!=index:other |= t
            private.append(list(elements(line&~other)))
        signs={}
        for s,t in combinations(range(4),2):
            u,v=[k for k in range(4) if k not in (s,t)]
            center=allaxes[u]&allaxes[v]
            images=[]
            for p in private[s]:
                target=next(l for l in lines if l&center and l>>p&1)
                images.append(next(k for k,z in enumerate(private[t]) if target>>z&1))
            signs[s,t]=parity(images)
        assert sum(signs[key] for key in ((0,1),(1,2),(0,2)))%2==parity(h)
        assert sum(sum(signs[key] for key in combinations(face,2))%2 for face in combinations(range(4),3))%2==0
    I=sum(square[i][k]==square[j][l] and square[i][l]==square[j][k]
          for i,j in combinations(range(n),2) for k,l in combinations(range(n),2))
    assert fix==4*I
    if n%2:assert odd%2==comb(n,2)%2
    # Each projected grid trace plus its interior is a true permutation.
    classes=[[lines[d*q+s] for s in range(q)] for d in range(1,q)]
    cells=(1<<(q*q))-1
    bo=sum(1<<(x*q+y) for x,y in product(range(q),repeat=2) if min(x,y)<2)
    for family in classes:
        assert sum(l&bo for l in family)==bo
        assert sum(l&(cells^bo) for l in family)==cells^bo
    for i,j in combinations(range(q-1),2):
        assert all(((x&y&bo).bit_count()+(x&y&(cells^bo)).bit_count())==1 for x,y in product(classes[i],classes[j]))
    return I,odd


if __name__=='__main__':
    for n in FIELDS: print(n,run(n))
