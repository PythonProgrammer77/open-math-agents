"""Exact sign patterns and ternary lifts of short binary affine net relations."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path
import json


def populations(widths):
    directions=tuple(range(len(widths)))
    patterns=[s for s in product((-1,1),repeat=len(widths)) if prod(s)==1]
    means=tuple(Fraction(6-n,6) for n in widths)
    characters={}
    for d in range(3):
        for subset in combinations(directions,d):
            complement=tuple(i for i in directions if i not in subset)
            key=min(subset,complement,key=lambda t:(len(t),t))
            value=prod(means[i] for i in subset)
            if key in characters and characters[key]!=value:
                return None
            characters[key]=value
    assert len(characters)==len(patterns)
    counts=[144*sum(v*prod(s[i] for i in subset) for subset,v in characters.items())/len(patterns)
            for s in patterns]
    if min(counts)<0 or any(n.denominator!=1 for n in counts):
        return None
    counts=list(map(int,counts))
    assert sum(counts)==144
    for i,j in combinations(directions,2):
        assert sum(n for s,n in zip(patterns,counts) if s[i]==s[j]==-1)==widths[i]*widths[j]
    return patterns,counts


def profiles(k):
    for widths in combinations_with_replacement((2,4,6),k):
        for flip in (False,True):
            if flip and 6 in widths:
                continue
            actual=(*widths[:-1],12-widths[-1] if flip else widths[-1])
            dist=populations(actual)
            if dist is not None:
                yield actual,*dist


def ternary_lifts(widths,patterns,counts):
    for t in product(range(3),repeat=len(widths)+1):
        if next((a for a in t if a),0)!=1:
            continue
        hist=Counter()
        for s,n in zip(patterns,counts):
            hist[(t[0]+sum(a*b for a,b in zip(t[1:],s)))%3]+=n
        hist.update(c*(12-2*a)%3 for a,c in zip(widths,t[1:]))
        yield (hist[1],hist[2]),t


def nullity(columns):
    pivots={}
    for col in columns:
        while col:
            j=col.bit_length()-1
            if j not in pivots:
                pivots[j]=col
                break
            col ^= pivots[j]
    return len(columns)-len(pivots)


def mckay():
    rows=json.loads(Path(__file__).with_name('mckay-seven-net.json').read_text())['rows']
    assert len(rows)==144 and all(len(row)==7 and set(row)<=set(range(12)) for row in rows)
    assert all(len({(row[i],row[j]) for row in rows})==144 for i,j in combinations(range(7),2))
    blocks=[[sum(1<<p for p,row in enumerate(rows) if row[i]==j)
             for j in range(12)] for i in range(7)]
    hist={}
    for k in range(3,8):
        h=Counter()
        for dirs in combinations(range(7),k):
            # Select even masks avoiding symbol 11, then quotient the affine space by constants.
            gens=[blocks[i][j]^blocks[i][10] for i in dirs for j in range(10)]
            h[nullity(gens+[(1<<144)-1])]+=1
        hist[k]=dict(h)
    assert hist=={3:{0:19,2:16},4:{4:21,0:12,2:2},5:{6:16,0:3,8:1,2:1},
                  6:{8:5,12:2},7:{16:1}}
    return hist


if __name__=='__main__':
    assert len(list(profiles(3)))==1
    expected={(2,6,6,6):37,(4,4,4,4):36,(4,6,6,6):37,(6,6,6,6):36}
    assert {x for x,_,_ in profiles(4)}==set(expected)
    for widths,patterns,n in profiles(4):
        light=[]
        for s in patterns:
            if s[0]<0:
                continue
            centers=[s[i]*(3-widths[i]//2)%3 for i in range(4)]
            pos=n[patterns.index(s)]+centers.count(1)
            neg=n[patterns.index(tuple(-u for u in s))]+centers.count(2)
            light.append(tuple(sorted((pos,neg))))
        assert min(map(sum,light))==expected[widths]
        print('Four directions',widths,'antipodal lifts',sorted(light))
    assert len(list(profiles(5)))==16
    balanced=(6,)*5
    p,n=populations(balanced)
    assert n==[9]*16
    assert min(sum(ab) for ab,_ in ternary_lifts(balanced,p,n))==54
    print('Five balanced directions: every nonzero ternary affine-linear lift has weight at least 54.')
    print('McKay seven-net relation dimensions:',mckay())
