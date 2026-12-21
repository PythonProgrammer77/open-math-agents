"""Independent orbit and mass audit for the rank-24 Steiner designs on 27 points."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import sys

def dot_line(line):
    return all(sum((v//3, v%3)[i] for v in line)%3==0 for i in (0,1))

lines=[l for l in combinations(range(9),3) if dot_line(l)]
points=list(product(range(3),repeat=2))
perms=[]
for a,b,c,d,s,t in product(range(3),repeat=6):
    if (a*d-b*c)%3:
        perm=tuple(3*((a*i+b*j+s)%3)+(c*i+d*j+t)%3 for i,j in points)
        image=[tuple(perm[v] for v in l) for l in lines]
        perms.append([(lines.index(tuple(sorted(im))), tuple(sorted(range(3),key=im.__getitem__))) for im in image])
assert len(perms)==432 and len(lines)==12

def coeffs(state):
    co=[];k=0
    for l in lines:
        if 0 in l:co.append((1,1,1))
        else:
            co.append((1,1+(state>>k&1),1+(state>>(k+1)&1)))
            k+=2
    return co

def moved(co,perm):
    moved=[None]*12
    for (dest,order),row in zip(perm,co):moved[dest]=[row[j] for j in order]
    point=[1]*9
    for l,row in zip(lines,moved):
        if l[0]==0:
            for v,a in zip(l,row):point[v]=row[0]*a%3
    state=0;k=0;scales=[]
    for l,row in zip(lines,moved):
        v=[point[p]*s%3 for p,s in zip(l,row)]
        scales.append(v[0])
        if l[0]:
            for a in v[1:]:
                state|=(v[0]*a%3-1)<<k
                k+=1
        else:assert v[0]==v[1]==v[2]
    return state,scales

def basis(rows):
    piv={}
    for row in rows:
        row=list(row)
        for p in sorted(piv):
            a=row[p]
            if a:row=[(x-a*y)%3 for x,y in zip(row,piv[p])]
        p=next((j for j,x in enumerate(row) if x),None)
        if p is not None:piv[p]=[x*row[p]%3 for x in row]
    return piv

def norm(row,piv):
    for p in sorted(piv):
        if row[p]:
            s=row[p];row=[(a-s*b)%3 for a,b in zip(row,piv[p])]
    return tuple(row)

def design_rank(co,rhs):
    blocks=[(3*v,3*v+1,3*v+2) for v in range(9)]
    for l,c,r in zip(lines,co,rhs):
        blocks.extend(tuple(3*p+t for p,t in zip(l,x)) for x in product(range(3),repeat=3) if sum(a*b for a,b in zip(c,x))%3==r)
    assert len(blocks)==117
    return len(basis([[int(k in block) for k in range(27)] for block in blocks]))

def main(path):
    groups=defaultdict(list)
    for i,line in enumerate(Path(path).read_text().splitlines()):
        state,*rhs=map(int,line.split())
        assert 0<=state<65536 and len(rhs)==12 and all(v in (0,1,2) for v in rhs)
        groups[state].append((i,rhs))
    total=0;covered=set();ranks=Counter()
    for state,lst in groups.items():
        co=coeffs(state)
        moves=[moved(co,p) for p in perms]
        orbit={s for s,_ in moves}
        assert not covered.intersection(orbit)
        covered.update(orbit)
        stab=[(p,w) for p,(s,w) in zip(perms,moves) if s==state]
        assert len(stab)*len(orbit)==432
        piv=basis([[c[l.index(v)] if v in l else 0 for l,c in zip(lines,co)] for v in range(9)])
        seen=set()
        for index,rhs in lst:
            images=set()
            for perm,scales in stab:
                target=[0]*12
                for (j,_),a in zip(perm,rhs):target[j]=a*scales[j]%3
                images.add(norm(target,piv))
                images.add(norm([-v%3 for v in target],piv))
            assert not seen.intersection(images)
            seen.update(images)
            total+=len(images)*3**len(piv)*len(orbit)*2**8
            k=design_rank(co,rhs)
            assert k==(23 if index==0 else 24)
            ranks[k]+=1
        assert len(seen)==3**(12-len(piv))
    assert len(covered)==2**16 and total==12**12
    print(f'{len(groups)} sign orbits, all {len(covered)} normalized sign matrices covered')
    print(f'{ranks[23]} rank-23 and {ranks[24]} rank-24 representatives; all {total} labeled Latin-square tuples covered exactly')
if __name__=='__main__':main(sys.argv[1])
