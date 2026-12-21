"""Integer ordinary spectra for both centered signs at both labeled coordinates."""
from functools import cache
from math import comb
from PencilGleason import data,product,mac_k
from SharedPencilCertificate import tables
from SignedPairDesign import sparse_neighbors

@cache
def one_base(e):
    if e==1:return data()[1]
    w,_,_=sparse_neighbors(e,1);base=[0]*157
    for j in range(14):
        goal=w[3*j] if j<13 else 0
        col=product(([1,0,0,8],39-3*j),([0,0,0,1,0,0,-3,0,0,3,0,0,-1],j))
        c=goal-base[3*j]
        for i,z in enumerate(col):base[i]+=c*z
    return base

@cache
def forms(e,h):
    if (e,h)==(1,1):return tables()
    from flint import fmpq_mat
    _,base,v,_,_=data();weights=list(range(0,157,3));S=3**77;_,u,d=sparse_neighbors(e,h);b0=one_base(e);b1=one_base(h)
    rows=[[mac_k(i,j)+S*(i==j) for i in weights]+[(b0[j]+b1[j])*S] for j in weights]
    for j in range(0,40,3):rows.append([int(i==j) for i in weights]+[u[j]])
    for j in range(38):
        if j%3:rows.append([mac_k(i,j) for i in weights]+[S*d[j]])
    red,rank=fmpq_mat(rows).rref();assert rank==53;z=[0]*157
    for i,k in enumerate(weights):assert red[i,53].denominator==1;z[k]=int(red[i,53])
    dual=[]
    for j in range(157):
        q,r=divmod(sum(mac_k(i,j)*z[i] for i in weights),S);assert r==0;dual.append(q)
    _,a,b=forms(1,1)
    return z+dual,a,b
