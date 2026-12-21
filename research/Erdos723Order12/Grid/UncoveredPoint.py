"""Replay a rational one-point relaxation with no short nonsparse nonzero-syndrome word at O."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import sys

from WeightedPair import weight_factor

HERE=Path(__file__).resolve().parent
ENUM=HERE.parent/'Enumerators'
sys.path.insert(0,str(ENUM))
from Verify import check_complete

C=(2492428221430,587387542630,129804242330,26707923242,5073247586,880480986,137826051,19140891,2307767,234479,19229,1189,49,1)


def negate(w):
    a,b,x=w
    return (b,a,-x%3)


def key(w,flag):
    a,b,x=w
    on,i,j=flag
    local=(13-i-j,i,j)
    outside=(157-a-b-local[0],a-i,b-j)
    choices=[]
    for shift in range(3):
        rotated=tuple(local[(k-shift)%3] for k in range(3))
        counts=tuple(y+z for y,z in zip(outside,rotated))
        t=(counts[1],counts[2],(x+on*shift)%3)
        choices.append((t,(on,rotated[1],rotated[2])))
        choices.append((negate(t),(on,rotated[2],rotated[1])))
    return min(choices)


def verify(filename='uncovered-point-rational.json'):
    data=json.loads((HERE/filename).read_text())
    den=int(data['denominator'])
    complete={tuple(c):int(v) for c,v in data['complete']}
    words={tuple(c):int(v) for c,v in data['words']}
    flags={(tuple(c),tuple(f)):int(v) for c,f,v in data['flags']}
    assert min(den,*complete.values(),*words.values(),*flags.values())>0
    sparse={tuple(c):n for c,n in json.loads((ENUM/'sparse6.json').read_text())}
    classes=[tuple(c) for c in json.loads((ENUM/'geometric-affine.json').read_text())['classes']]
    assert set(complete)<=set(classes) and complete[157,0,0]==den
    check_complete(complete)
    assert all(complete.get(c,0)>=den*n for c,n in sparse.items())
    counts=lambda t:words.get(min(t,negate(t)),0)
    total=point=bias=0
    used=set()
    layers=json.loads((ENUM/'flags40.json').read_text())['layers']
    allowed={}
    for layer in layers:
        _,a,b=layer['counts']
        for neg in (False,True):
            allowed[b if neg else a,a if neg else b]={(j,i) if neg else (i,j) for _,i,j in layer['types']}
    for a,b in allowed:
        w=a+b;k=w//3
        if w>40:continue
        c=tuple(sorted((157-w,a,b),reverse=True))
        assert sum(counts((a,b,x)) for x in range(3))==complete.get(c,0)-den*sparse.get(c,0)
        for x in range(3):
            t=(a,b,x);n=counts(t);s=(a-b)%3
            if s and x:assert n==0
            assert (157-w,a,b)[x]>0 or n==0
            hist=[0]*9
            for on in range(2):
                for i,j in allowed[a,b]:
                    loc=(13-i-j,i,j)
                    if not 0<=loc[x]-on<=(157-w,a,b)[x]-1:continue
                    kf=key(t,(on,i,j));m=flags.get(kf,0)
                    if m:used.add(kf)
                    feat=(1,i,j,i*(i-1),i*j,j*(j-1),on,on*i,on*j)
                    hist=[v+m*f for v,f in zip(hist,feat)]
            expected=(157,13*a,13*b,a*(a-1),a*b,b*(b-1),13,a+12*(x==1),b+12*(x==2))
            # Entirely sparse or impossible low families have no nonsparse orbit.
            assert hist==[n*f for f in expected],(t,hist,n)
            if s==1:
                total+=C[k]*n
                point+=k*weight_factor(k)*(157*int(x!=0)-w)*n
                bias+=k*weight_factor(k)*(a-b)*n
            if s==0:
                total-=C[k]*n
                point+=(52-k)*weight_factor(k)*(157*int(x!=0)-w)*n
    assert used==set(flags)
    assert total==1722147958960*den and point==bias==0
    from TransferBounds import cuts
    from SignedCapacities import saved_rules,certificate_rows
    rules=cuts(classes)[1]+saved_rules(classes)+certificate_rows()
    X=[complete.get(c,0) for c in classes]
    for label,coeff in rules:
        assert sum(v*X[i] for i,v in coeff.items())>=0,label
    print('All complete Fourier coefficients,',len(rules),'transfer inequalities, and every marked line orbit passed exactly.')
    print('Nonsparse signed words incident with the chosen point:',0,'in this rational relaxation.')
    print('Positive word classes',len(words),'positive flag orbits',len(flags),'denominator',den)


if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'uncovered-point-rational.json')
