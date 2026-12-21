"""All four sign choices of the neighbor identity, with an integer annihilator certificate."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import json
from MarkedPairSparse import marked_words
from PairDesign import kraw


def coefficients():
    c=[0]*40;c[38]=4;other=[j for j in range(38) if j%3]
    for i,r in json.loads(Path(__file__).with_name('pair-mod-four.json').read_text()):
        if i<53:j=3*i
        elif i>=66:j=other[i-66]
        else:continue
        z=-(3**77)*Fraction(r);assert z.denominator==1;c[j]=int(z)
    assert (c[38],c[39])==(4,1)
    assert all(sum(k*kraw(156,3*r,j) for j,k in enumerate(c))==3**78*comb(52-r,39) for r in range(53))
    return c


def sparse_neighbors(e,h):
    w=Counter();u=Counter();d=Counter()
    for (s,o,p,wt),v in marked_words().items():
        a=e*o%3;b=h*p%3;extra=(a+b-s)%3
        j=wt-int(o!=0)-int(p!=0)+int(extra!=0)
        assert j%3==2*(a-s)*(b-s)%3
        d[j]+=v
        if a==s:w[wt-int(o!=0)]+=v
        if a==b==s:u[j]+=v
    return w,u,d


def constants():
    c=coefficients();result={}
    for e,h in product((1,-1),repeat=2):
        w,u,d=sparse_neighbors(e,h)
        z=3*sum(comb(52-r,39)*u[3*r] for r in range(13))-sum(k*d[j] for j,k in enumerate(c[:38]))
        assert z%4==0 and (z-4*d[38])%8==0
        result[e,h]=(z-4*d[38])//8
        assert result[e,h]==109690952800
    return result


if __name__=='__main__':print('signed constants for each ordered sign choice',constants())
