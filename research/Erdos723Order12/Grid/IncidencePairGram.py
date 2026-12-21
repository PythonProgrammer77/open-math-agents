"""Common-coordinate ternary and mod-nine Gram obstructions for the weight-40 family."""
from itertools import combinations
from pathlib import Path
import argparse
import json

from RepairPairPopulations import K as LAMBDA, inputs, totals, verify as verify_neighbors

HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(157),2))
OLD = HERE/'pair-populations-repaired.json'
NEW = HERE/'incidence-pair-mod9.json'


def gram(record):
    rows = inputs()
    m = sum(n for a,b,n in rows)
    r = 4*LAMBDA
    vertices = [record['regular']]*156 + [record['exceptional']]
    p = [totals(rows,v)[0] for v in vertices]
    if 'positive_pairs' in record:
        values = record['positive_pairs']
    else:
        graph = set(map(tuple,record['extra_pairs']))
        values = [record['exceptional_pairs'][i] if j == 156 else
                  record['common_positive_pair'] + int((i,j) in graph) for i,j in PAIRS]
    a = [[0]*157 for _ in p]
    k = [[0]*157 for _ in p]
    for i in range(157):
        a[i][i] = p[i]
        k[i][i] = m+3*r-4*p[i]
    for (i,j),pp in zip(PAIRS,values,strict=True):
        assert (p[i]+p[j]) % 2 == 0
        a[i][j] = a[j][i] = pp
        k[i][j] = k[j][i] = 4*pp-5*((p[i]+p[j])//2)+m+2*r+LAMBDA
        assert k[i][j]%3 == (pp-p[i]-p[j]+m)%3
    return a,k


def obstruction():
    from flint import nmod_mat
    record = json.loads(OLD.read_text())
    rows = inputs()
    a,k = gram(record)
    A, Z = nmod_mat(a,3), nmod_mat(k,3)
    ranks = A.rank(),Z.rank(),(Z*Z).rank()
    dot = sum(k[1][j]*k[j][0] for j in range(157))%3
    assert ranks == (157,156,156) and dot==2
    profile = [((record['regular'][2*i]-record['regular'][2*i+1]-n)%3,
                (record['exceptional'][2*i]-record['exceptional'][2*i+1]-n)%3)
               for i,(a,b,n) in enumerate(rows)]
    assert sum(a!=b for a,b in profile)==5
    print('Archived labeled witness: ranks of A, reduced K, and its square',ranks,'entry (1,0) of the square',dot)
    print('Five composition point sums would give a singleton in the ternary row span.')


def marked_vectors():
    # v is the difference of two actual intersecting lines: each has twelve private points.
    # The exceptional point is on the first line; point 24 is outside the two lines.
    v = [int(i<11 or i==156)-int(11<=i<23) for i in range(157)]
    w = [int(i==156)-int(i==24) for i in range(157)]
    assert v.count(1)==v.count(-1)==12 and sum(w)==0 and sum(x*y for x,y in zip(v,w))==1
    return v,w


def build():
    rows=inputs()
    old=json.loads(OLD.read_text())
    delta=[-3,3,-2,0,1,3,-2,3,-3,1,-3,2,0,0,0,0]
    regular=[a+b for a,b in zip(old['regular'],delta)]
    exceptional=[mass-156*x for mass,x in zip([t*n for a,b,n in rows for t in (a,b)],regular)]
    vertices=[regular]*156+[exceptional]
    m=sum(n for a,b,n in rows)
    p=[totals(rows,z)[0] for z in vertices]
    stars=[totals(rows,z)[2] for z in vertices]
    v,w=marked_vectors()
    def residue(i,j):
        target=6*(v[i]*w[j]+w[i]*v[j])
        return 7*(target+5*((p[i]+p[j])//2)-m-9*LAMBDA)%9
    floor=stars[-1]//156-9
    values={(i,156):floor+(residue(i,156)-floor)%9 for i in range(156)}
    carry,rem=divmod(stars[-1]-sum(values.values()),9)
    assert rem==0 and 0<=carry<=312
    for h in range(carry):
        values[h%156,156]+=9
    residual=[stars[i]-values[i,156] for i in range(156)]
    for shift in range(1,19):
        floor=min(residual)//155-shift
        ordinary={(i,j):floor+(residue(i,j)-floor)%9 for i,j in combinations(range(156),2)}
        left=residual.copy()
        for (i,j),n in ordinary.items():
            left[i]-=n
            left[j]-=n
        assert all(n%9==0 for n in left)
        degrees=[n//9 for n in left]
        if min(degrees)<0 or max(degrees)>155 or sum(degrees)%2:
            continue
        while max(degrees)>0:
            order=sorted(range(156),key=lambda i:(-degrees[i],i))
            i=order[0]
            chosen=order[1:1+degrees[i]]
            degrees[i]=0
            if any(degrees[j]==0 for j in chosen):
                break
            for j in chosen:
                degrees[j]-=1
                ordinary[min(i,j),max(i,j)]+=9
        else:
            values.update(ordinary)
            break
    assert len(values)==len(PAIRS)
    out={'compositions':rows,'regular':regular,'exceptional':exceptional,'positive_pairs':[values[pair] for pair in PAIRS]}
    NEW.write_text(json.dumps(out,separators=(',',':'))+'\n')


def check_repair():
    x=json.loads(NEW.read_text())
    rows=inputs()
    for vertex in (x['regular'],x['exceptional']):
        assert all((vertex[2*i]-vertex[2*i+1]-n)%3==0 for i,(a,b,n) in enumerate(rows))
    a,k=gram(x)
    v,w=marked_vectors()
    assert all((k[i][j]-6*(v[i]*w[j]+w[i]*v[j]))%9==0 for i in range(157) for j in range(157))
    assert all(a[i][j]%3==1 for i in range(157) for j in range(157))
    print('New witness: every K entry equals 6(vw^T+wv^T) modulo 9 for the stated line difference v.')
    print('All eight signed composition point sums vanish in each coordinate modulo three.')
    verify_neighbors(NEW)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--build',action='store_true')
    args=parser.parse_args()
    obstruction()
    if args.build:
        build()
    check_repair()
