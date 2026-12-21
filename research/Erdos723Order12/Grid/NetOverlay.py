"""Replay six simultaneous binary relations and their ternary lifts on a labeled seven-net."""
from collections import Counter,defaultdict
from itertools import combinations,product
from math import prod
import json
from pathlib import Path

from NetRelations import nullity

ROWS=json.loads(Path(__file__).with_name('mckay-seven-net.json').read_text())['rows']
BASES=[int(h,16) for h in ('4c3ccc149a58d82','bccffabe0cabdca','f1573c6bec302848',
                           'f029800a8ecf0e9ca','1553fc0003cff56a7c','40028da5ea453bf225')]
AFF=(1<<144)-1
FULL=(1<<157)-1
ZERO=(0,0)
ONE=(AFF,0)
BLOCKS=[[sum(1<<p for p,row in enumerate(ROWS) if row[j]==a) for a in range(12)] for j in range(7)]
LINES=[(a|(1<<(144+j)),0) for j,d in enumerate(BLOCKS) for a in d]


def masks(z):
    out=[]
    for j in range(7):
        a=z>>(10*j)&1023
        a|=(a.bit_count()%2)<<10
        if j==0 and z>>70&1:
            a^=4095
        out.append(a)
    return out


def relation(z):
    m=masks(z)
    odd=0
    for d,h in zip(BLOCKS,m):
        for i,x in enumerate(d):
            if h>>i&1:
                odd^=x
    assert odd==0
    return sum(a not in (0,4095) for a in m)


def add(x,y):
    a,b=x;c,d=y
    z=FULL^(a|b);w=FULL^(c|d)
    return ((a&w)|(z&c)|(b&d),(b&w)|(z&d)|(a&c))


def neg(x):
    return x[::-1]


def norm(x):
    return (x[0]|x[1]).bit_count()


def signs(j,mask):
    b=sum(v for i,v in enumerate(BLOCKS[j]) if mask>>i&1)
    delta=(12-2*mask.bit_count())%3
    infinity=1<<(144+j)
    return (AFF^b)|(infinity if delta==1 else 0), b|(infinity if delta==2 else 0)


def forms(v):
    if not v:
        yield ZERO
        return
    a=v[-1]
    for w in forms(v[:-1]):
        yield w
        yield add(w,a)
        yield add(w,neg(a))


def binkernel(columns):
    piv={};ker=[]
    for i,x in enumerate(columns):
        tag=1<<i
        while x:
            p=x.bit_length()-1
            if p not in piv:
                piv[p]=x,tag
                break
            a,b=piv[p];x^=a;tag^=b
        else:
            ker.append(tag)
    return ker


def binary_span(basis):
    space=[0]
    for x in basis:
        space.extend([x^y for y in space])
    assert len(set(space))==len(space)
    return space


def ternary_reduce(w,basis):
    for p in sorted(basis):
        if w[0]>>p&1:
            w=add(w,neg(basis[p]))
        elif w[1]>>p&1:
            w=add(w,basis[p])
    return w


def ternary_basis(rows):
    piv={}
    for v in rows:
        w=ternary_reduce(v,piv)
        a,b=w
        if a|b:
            p=(((a|b)&-(a|b)).bit_length()-1)
            piv[p]=w if a>>p&1 else neg(w)
    return piv


def projection(bases):
    space=binary_span(bases)
    widths=Counter(map(relation,space))
    assert set(widths)=={0,6,7}
    labels=[[tuple((masks(z)[j]>>i)&1 for z in bases) for i in range(12)] for j in range(7)]

    columns=[];coarse=[]
    for j,s in enumerate(labels):
        flags=[]
        for key in sorted(set(s)):
            chosen=[i for i,c in enumerate(s) if c==key]
            affine=sum(BLOCKS[j][i] for i in chosen);flags.append(affine)
            marker=1<<(144+j)
            coarse.append((affine|(marker if len(chosen)%3==1 else 0),
                           marker if len(chosen)%3==2 else 0))
        columns.append(flags[1:])
    for dirs in combinations(range(7),5):
        assert nullity([v for j in dirs for v in columns[j]]+[AFF])==0
    assert nullity([v for d in columns for v in d]+[AFF])==6

    two_lines=set()
    for j,d in enumerate(BLOCKS):
        for a,b in combinations(d,2):
            w=(a|b,1<<(144+j))
            two_lines.update((w,neg(w)))
    scans=Counter()
    for z in space[1:]:
        dims=[signs(j,m) for j,m in enumerate(masks(z))]
        # Scan all coefficients, including the zero combination; negations are counted here.
        for w in forms([ONE]+dims):
            wt=norm(w)
            if wt<40:
                assert not wt or w in two_lines
                scans[wt]+=1


    joint=ternary_basis(coarse)
    return widths,scans,joint,labels


def short_sources():
    generators=[d[i]^d[10] for d in BLOCKS for i in range(10)]+[AFF]
    all_relations=binary_span(binkernel(generators))
    candidates=set()
    for z in all_relations:
        codes=masks(z)
        ds=[j for j,c in enumerate(codes) if c not in (0,4095)]
        if len(ds) not in (3,4):
            continue
        mult=prod(-1 if codes[j]==4095 else 1 for j in range(7) if j not in ds)
        cols=[signs(j,codes[j]) for j in ds]
        for e in product((-1,1),repeat=len(ds)):
            if prod(e)!=mult:
                continue
            w=ONE if len(ds)==3 else ZERO
            for eps,col in zip(e,cols):
                w=add(w,col if eps==1 else neg(col))
            w=min(w,neg(w))
            if norm(w)<40:
                candidates.add(w)
    assert len(candidates)==705
    return candidates


def three_shifts(joint,words):
    ll=LINES+[(FULL^AFF,0)]
    terms=[(i,x) for i,l in enumerate(ll) for x in (l,neg(l))]
    rs=[ternary_reduce(w,joint) for _,w in terms]
    lookup=defaultdict(list)
    lookup[ZERO].append((-1,ZERO))
    for i,((k,x),rx) in enumerate(zip(terms,rs)):
        lookup[rx].append((k,x))
        for j in range(i):
            m,y=terms[j]
            if m!=k:
                lookup[add(rx,rs[j])].append((k,add(x,y)))
    seen=set()
    for w in words:
        residue=ternary_reduce(w,joint)
        for _,s in lookup.get(neg(residue),()):
            y=add(w,s)
            if norm(y)<40:
                seen.add(min(y,neg(y)))
        for ((k,l),r) in zip(terms,rs):
            head=add(w,l)
            for last,s in lookup.get(neg(add(residue,r)),()):
                if k>last:
                    y=add(head,s)
                    if norm(y)<40:
                        seen.add(min(y,neg(y)))
    return seen


def check():
    widths,scan,joint,labels=projection(BASES)
    assert widths=={0:1,6:13,7:50} and scan=={0:89,25:118} and len(joint)==57
    assert [len(set(s)) for s in labels]==[6,10,9,9,12,11,6]
    words=short_sources()
    assert all(ternary_reduce(w,joint)!=ZERO for w in words)
    rect=sum(1<<i for i,row in enumerate(ROWS) if row[0] in (1,2,6,8,9,10)
             and row[5]%2==1 and row[6]%2==0)
    assert rect.bit_count()==36 and (0,rect) in words
    y=add(add((0,rect),LINES[9]),LINES[10])
    assert ternary_reduce(y,joint)==ZERO and tuple(x.bit_count() for x in y)==(12,25)
    assert [(y[0]&x).bit_count() for x in BLOCKS[0]]==[0]*9+[6,6,0]
    groups=[]
    for j,s in enumerate(labels):
        d=[]
        for k in set(s):
            idx=[i for i,a in enumerate(s) if a==k]
            m=1<<(144+j)
            d.append((sum(BLOCKS[j][i] for i in idx)|(m if len(idx)%3==1 else 0),
                      m if len(idx)%3==2 else 0))
        groups.append(d)
    for k in range(1,5):
        sub=[J for J in combinations(range(7),k)
             if ternary_reduce(y,ternary_basis([v for j in J for v in groups[j]]))==ZERO]
        assert sub==([(0,4,5,6)] if k==4 else [])
    alternative=[int(h,16) for h in ('db3c14f0a14c48','f1540f6bca557c00','f065bcc69a5556448',
                  '155170f07039fe9bb6','26667269dbea0173f2','40080e990d9cf58c0b')]
    widths,scan,other,labels=projection(alternative)
    assert widths=={0:1,6:9,7:54} and scan=={0:81,25:92} and len(other)==65
    assert [len(set(s)) for s in labels]==[7,11,9,10,12,10,12]
    assert not three_shifts(other,words)
    print('Both Boolean closures have dimension six and every nonzero relation uses at least six directions.')
    print('First joint ternary rank 57: explicit nonsparse (12,25) word on four coarsened directions.')
    print('Second joint ternary rank 65: no short word from any of 705 seeds and up to three signed lines.')


if __name__=='__main__':
    check()
