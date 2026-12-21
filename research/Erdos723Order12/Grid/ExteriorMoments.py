"""Exterior pencil populations by signed block type. Produces exact integer dual checks."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from math import comb,lcm,gcd
from pathlib import Path
import json,sys
from TypePencils30 import HERE,profiles,point_options,pattern_system


def position_data(o, y):
    ns=o['multiplicities'];bs=o['patterns']
    output={}
    for x,n in enumerate(ns):
        if not n:continue
        choices=point_options(ns,bs,x)
        target=Counter({j:y[j]*b.count(x) for j,b in enumerate(bs) if x in b and y[j]})
        good=[]
        for chosen in combinations_with_replacement(range(len(choices)),n):
            got=Counter(j for z in chosen for j in choices[z])
            if got==target:good.append(chosen)
        if not good:return None
        output[x]=(choices,good)
    return output


def coordinates(o,y,points):
    bs=o['patterns'];types=len(bs)
    keys=[('total',)]+[('one',i) for i in range(types)]
    keys += [('pair',i,j) for i,j in combinations_with_replacement(range(types),2)]
    keys += [('choice',x) for x in points]
    ix={k:i for i,k in enumerate(keys)}
    rhs=[157-sum(o['multiplicities'])]+[(13-len(b))*v for v,b in zip(y,bs)]
    rhs += [comb(y[i],2) if i==j else y[i]*y[j]
            for i,j in combinations_with_replacement(range(types),2)]
    rhs += [1]*len(points)
    def pairs(row):
        return Counter(ix['pair',min(i,j),max(i,j)] for i,j in combinations(row,2))
    fixed=set()
    all_opts=[]
    for x,(choices,good) in points.items():
        v=[]
        for opt in good:
            col=Counter({ix['choice',x]:1})
            for k in opt:col.update(pairs(choices[k]))
            v.append(col)
        if len(v)==1:
            for j,a in v[0].items():rhs[j]-=a
        else:all_opts.extend(v)
    if min(rhs)<0:return keys,rhs,[],[]
    allowed=[];columns=[]
    for row in profiles(o['multiplicities'],bs,8,13):
        occ=Counter(row)
        if any(v>y[j] for j,v in occ.items()):continue
        col=pairs(row)
        if any(v>rhs[j] for j,v in col.items()):continue
        col[0]=1
        col.update({ix['one',j]:v for j,v in occ.items()})
        allowed.append(row);columns.append(col)
    return keys,rhs,columns,all_opts


def model(o,y):
    points=position_data(o,y)
    assert points
    keys,rhs,ext,opts=coordinates(o,y,points)
    print('profile decompositions per repeated label',[len(v) for s,v in points.values() if len(v)>1],
          'usable exterior profiles',len(ext),'pencil options',len(opts),flush=True)
    return keys,rhs,ext+opts


def sparse(cols,n):
    import numpy as np
    from scipy.sparse import csc_matrix
    ids=[];data=[];start=[0]
    for col in cols:
        ids.extend(col);data.extend(col.values());start.append(len(ids))
    return csc_matrix((np.array(data,dtype=np.int8),np.array(ids,dtype=np.int32),
                       np.array(start,dtype=np.int32)),shape=(n,len(cols)))


def check_dual(cols,rhs,w):
    assert sum(a*b for a,b in zip(rhs,w))<0
    assert all(sum(w[i]*a for i,a in c.items())>=0 for c in cols)


def solve(o,idx,cert):
    from scipy.optimize import linprog
    import numpy as np
    rank,y=pattern_system(o)
    assert rank==len(y),'this entry point assumes its internal type counts are unique'
    keys,rhs,cols=model(o,y)
    if cert.exists():
        proof=json.loads(cert.read_text())
        w=[0]*len(keys)
        for key,a in proof['dual']:w[keys.index(tuple(key))]=a
        check_dual(cols,rhs,w)
        print(idx,'verified exact separator',sum(a*b for a,b in zip(rhs,w)),flush=True)
        return
    A=sparse(cols,len(rhs));print(idx,'matrix',A.shape,'nonzero',A.nnz,flush=True)
    # First try the cone separator, which has only one variable per equation.
    dual=linprog(np.zeros(len(rhs)),A_ub=-A.T,b_ub=np.zeros(A.shape[1]),
                 A_eq=[rhs],b_eq=[-1],bounds=(None,None),method='highs',options={'time_limit':90})
    print(idx,'dual',dual.message,flush=True)
    if dual.success:
        for den in (20,100,1000,10000,1000000):
            fr=[Fraction(float(v)).limit_denominator(den) for v in dual.x]
            m=lcm(*(v.denominator for v in fr));w=[int(m*v) for v in fr]
            if sum(a*b for a,b in zip(rhs,w))<0 and all(sum(w[i]*a for i,a in c.items())>=0 for c in cols):
                check_dual(cols,rhs,w)
                cert.write_text(json.dumps(dict(case=idx,dual=[(keys[i],a) for i,a in enumerate(w) if a]),separators=(',',':'))+'\n')
                print(idx,'exact separator',len([a for a in w if a]),sum(a*b for a,b in zip(rhs,w)),flush=True)
                return


if __name__=='__main__':
    cases=json.loads((HERE/'Inputs/support30.json').read_text())['instances']
    for idx in map(int,sys.argv[1:]):
        solve(cases[idx],idx,HERE/f'exterior-dual-{idx}.json')
