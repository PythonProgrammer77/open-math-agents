"""Sparse common words and exact rank constraints for two punctured self-dual neighbors."""
from math import comb
from collections import Counter
from PencilGleason import data,mac_k

TYPES={'Z':(12,0,0),'R':(10,1,1),'T':(9,3,0),'N':(9,0,3)}


def constrained(shape,mark,value):
    # On the marked block its shift cancels from the center equality.
    shape=Counter(shape);shape[mark]-=1
    dp=Counter({(0,0):1})
    for kind,k in shape.items():
        for _ in range(k):
            out=Counter();freq=TYPES[kind]
            for (wt,s),n in dp.items():
                for c in range(3):out[wt+12-freq[(-c)%3],(s+c)%3]+=n
            dp=out
    result=Counter();freq=TYPES[mark]
    for (wt,s),n in dp.items():
        if s==value:
            for c in range(3):result[wt+12-freq[(-c)%3]]+=n
    return result


def sparse():
    result=Counter()
    def add(count,shape,mark,proportions):
        for value,prop in enumerate(proportions):
            mass,rem=divmod(count*prop,12);assert rem==0
            for wt,n in constrained(shape,mark,value).items():result[wt]+=n*mass
    add(1,'Z'*13,'Z',(12,0,0))
    add(1584,'R'*12+'Z','Z',(12,0,0));add(19008,'R'*12+'Z','R',(10,1,1))
    for key,prop in [('T',(9,3,0)),('N',(9,0,3))]:
        concurrent=156*comb(12,3);marked=12*comb(12,3)
        add(marked,key*12+'Z','Z',(12,0,0));add(concurrent-marked,key*12+'Z',key,prop)
        nonconcurrent=comb(144,3)-concurrent;double=12*comb(12,2)*132
        add(double,'R'*3+key*10,'R',(10,1,1));add(nonconcurrent-double,'R'*3+key*10,key,prop)
    all_sparse=data()[0]
    assert all(result[w]<=all_sparse[w] for w in range(157))
    assert 3*sum(result.values())==sum(all_sparse)
    return result


def system(full_dual=False):
    from flint import fmpq_mat
    common=sparse();_,b,v,_,_=data();weights=list(range(0,157,3));scale=3**77
    rows=[[mac_k(i,j)+int(i==j)*scale for i in weights]+[-scale*v[j],2*scale*b[j]] for j in weights]
    for j in weights:
        if j>=39:break
        rows.append([int(i==j) for i in weights]+[0,common[j]])
    if full_dual:
        from MarkedPairSparse import census
        known=census()
        for j in range(38):
            if j%3:rows.append([mac_k(i,j) for i in weights]+[0,scale*sum(v for (a,b,k),v in known.items() if k==j)])
    mat=fmpq_mat(rows);a=fmpq_mat([r[:-1] for r in rows]);assert mat.rank()==a.rank()
    return a,mat


if __name__=='__main__':
    c=sparse();print('common sparse through 39',[(j,c[j]) for j in range(40) if c[j]])
    a,b=system();print('variables, rank, free parameters, augmented rank',a.ncols(),a.rank(),a.ncols()-a.rank(),b.rank())

    a,b=system(True);print('after all forced isotropic and anisotropic dual weights through 37',a.ncols(),a.rank(),a.ncols()-a.rank(),b.rank())
