"""Certify whether different subset-rank tables with the same ordinary moments can repair a cut."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from math import comb
import json
from SquareCuts import ordinary,populations,Form


def interpolate(points):
    total=[Q(0)]*len(points)
    for x,y in points:
        coeff=[Q(y)]
        for z,_ in points:
            if x==z:continue
            new=[Q(0)]*(len(coeff)+1)
            for k,a in enumerate(coeff):
                new[k]-=z*a/(x-z);new[k+1]+=a/(x-z)
            coeff=new
        total=[a+b for a,b in zip(total,coeff)]
    return total


def at(poly,x):
    v=0
    for a in reversed(poly):v=v*x+a
    return v


def majorize(row,coeff,degree,maxrank):
    # Contact points among the first few values and the upper endpoint suffice for these
    # certificates. Every candidate is subsequently verified on the entire domain.
    candidates=sorted(set(range(min(7,maxrank+1)))|{maxrank})
    best=None
    moment=[sum(v*3**(a*t) for t,v in row.items()) for a in range(degree+1)]
    for points in combinations(candidates,degree+1):
        p=interpolate([(3**i,coeff.get(i,0)) for i in points])
        if any(at(p,3**i)<coeff.get(i,0) for i in range(maxrank+1)):continue
        val=sum(v*z for v,z in zip(p,moment))
        if best is None or val<best[0]:best=(val,p)
    if best is None:
        p=[Q(max(0,*coeff.values()))]+[Q(0)]*degree
        best=moment[0]*p[0],p
    return best


def bound(layer,side,form,degree):
    rank=79-side;total=Q(0);polys={}
    for j in sorted({s for s,t in form}):
        c={t:k for (s,t),k in form.items() if s==j}
        upto=min(j,157-rank)
        v,p=majorize(layer[j],c,degree,upto)
        total+=v;polys[j]=p
    return total,polys


if __name__=='__main__':
    here=Path(__file__).resolve().parent
    cut=json.loads((here/'square-witness-cut.json').read_text())
    side=cut['side'];rows=ordinary(populations(),side)
    facet=Form({(j,t):a for j,t,a in cut['coefficients']})
    certificates={}
    for deg in (1,2,3):
        val,poly=bound(rows,side,facet,deg)
        print('genus',deg,'upper-bound sign',(val>0)-(val<0),'normalized',float(val/comb(157,74)))
        certificates[deg]=dict(bound=str(val),polynomials={j:list(map(str,p)) for j,p in poly.items()})
    (here/'square-moment-certificate.json').write_text(json.dumps(certificates,separators=(',',':'))+'\n')
