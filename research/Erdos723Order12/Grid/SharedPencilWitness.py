"""Test the exact one- and two-center averages of an archived complete-enumerator witness."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
from math import comb
import json
from PencilGleason import data,mac_k
from SharedPencil import sparse
from MarkedPairSparse import census


def project(file):
    raw=json.loads(file.read_text());W=[0]*157;U=[0]*157
    for sym,y in zip(raw['classes'],raw['values']):
        y=Fraction(y)
        for z,a,b in set(permutations(sym)):
            s=(a-b)%3;c=(z,a,b)[s];w=156-z+(s==0)
            if c:
                W[w]+=c*y;U[w]+=c*(c-1)*y
    return [Fraction(x,157) for x in W],[Fraction(x,157*156) for x in U]


def verify(file):
    w,u=project(file);assert w[0]==u[0]==1 and sum(w)==3**78 and sum(u)==3**77
    known,base,v,_,_=data();common=sparse();value=w[39]
    assert all(base[j]+value*v[j]==w[j] and w[j]>=known[j] for j in range(157))
    assert all(u[j]>=common[j] and w[j]-u[j]>=known[j]-common[j] for j in range(157))
    assert all(u[j]==common[j] for j in range(39))
    dual=[sum(mac_k(i,j)*u[i] for i in range(0,157,3))/3**77 for j in range(157)]
    assert all(x>=0 for x in dual) and all(dual[j]==2*w[j]-u[j] for j in range(0,157,3))
    marked=census()
    for j in range(157):
        known=sum(y for (a,b,k),y in marked.items() if k==j)
        assert dual[j]>=known and (j>=38 or dual[j]==known)
    return w,u,dual


if __name__=='__main__':
    f=Path(__file__).resolve().parents[1]/'Overlap/pack-complete-witness.json'
    w,u,d=verify(f);print('averaged center A39 and two-center U39',w[39],u[39]);print('verified 157 rational dual coefficients, sparse lower bounds and point projections')

    root=Path(__file__).resolve().parents[1]
    w,u,du=verify(root/'Enumerators/coupled-complete-witness.json')
    p=json.loads((root/'Overlap/joint-family/signed-johnson-local-integer.json').read_text())['point_populations']
    local=[2*a for a,b in p];assert sum(local)==157*w[39]
    sparse_w,base,v,_,_=data();sparse_u=sparse()
    for A in set(local):
        for B in set(local):
            shift=(A+B-2*w[39])/4
            for j in range(157):
                uj=u[j]+shift*v[j];wj=min(base[j]+A*v[j],base[j]+B*v[j]);dj=du[j]+3*shift*v[j]
                assert uj>=sparse_u[j] and wj-uj>=sparse_w[j]-sparse_u[j] and dj>=0
                if j%3==0:assert dj==2*base[j]+(A+B)*v[j]-uj
    print('157 prescribed positive point populations and all 12246 rational pair spectra accepted')
    print('coupled ensemble means for W39, U39 and dual38',w[39],u[39],du[38])
