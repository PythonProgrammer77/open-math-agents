"""Derive and independently verify a linear certificate for the two-point identity."""
from fractions import Fraction
from pathlib import Path
import argparse,json
from PencilGleason import data,mac_k
from SharedPencil import sparse
from MarkedPairSparse import census

SCALE=3**77
WEIGHTS=list(range(0,157,3))


def rows():
    _,base,v,_,_=data();u=sparse();z=census();out=[]
    for j in WEIGHTS:
        out.append([mac_k(i,j)+int(i==j)*SCALE for i in WEIGHTS]+[-SCALE*v[j],2*SCALE*base[j]])
    for j in range(0,39,3):out.append([int(i==j) for i in WEIGHTS]+[0,u[j]])
    for j in range(38):
        if j%3:out.append([mac_k(i,j) for i in WEIGHTS]+[0,SCALE*sum(n for (a,b,k),n in z.items() if k==j)])
    return out


def derive(path):
    from flint import fmpq_mat
    r=rows();target=[Fraction(4*mac_k(i,38),SCALE)-4*(i==39) for i in WEIGHTS]+[1,877528250720]
    transpose=list(map(list,zip(*r)));b=fmpq_mat([[str(x) for x in q+[v]] for q,v in zip(transpose,target)])
    t,rank=b.rref();coeff=[Fraction(0)]*len(r)
    for i in range(rank):
        k=next(j for j in range(len(r)) if t[i,j]);coeff[k]=Fraction(str(t[i,len(r)]))
    path.write_text(json.dumps([[i,str(q)] for i,q in enumerate(coeff) if q],separators=(',',':'))+'\n')


def check(path):
    r=rows();cert=[(i,Fraction(c)) for i,c in json.loads(path.read_text())]
    coeff=[sum(q*r[i][j] for i,q in cert) for j in range(len(r[0]))]
    assert coeff==[Fraction(4*mac_k(i,38),SCALE)-4*(i==39) for i in WEIGHTS]+[1,877528250720]
    print('verified',len(cert),'rational multipliers on every variable and the constant')


def tables():
    from flint import fmpq_mat
    r=rows();s=[0]*53+[1];a=[int(i==39) for i in WEIGHTS]+[0];forms=[]
    for sv,uv in ((0,0),(8,0),(0,2)):
        t,rank=fmpq_mat(r+[s+[sv],a+[uv]]).rref();assert rank==54
        u=[0]*157
        for i,w in enumerate(WEIGHTS):
            assert t[i,54].denominator==1;u[w]=int(t[i,54])
        du=[]
        for j in range(157):
            q,b=divmod(sum(mac_k(i,j)*u[i] for i in WEIGHTS),SCALE);assert b==0;du.append(q)
        assert all((a%2==0 and b%2==0) for a,b in zip(u[1:],du[1:]))
        forms.append(u+du)
    zer,p,q=forms
    return zer,[x-y for x,y in zip(p,zer)],[x-y for x,y in zip(q,zer)]


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--derive',action='store_true');p=a.parse_args();out=Path(__file__).with_name('pair-mod-four.json')
    if p.derive:derive(out)
    check(out)
