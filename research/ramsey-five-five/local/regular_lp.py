"""Separate integral local inequalities for regular 43-vertex (5,5) graphs.

With numpy and highspy, run: python regular_lp.py graph6-file index prefix.
Every positive margin is recomputed on integer arrays over all legal subsets.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json
import sys

import highspy
import numpy as np


def setup(graph, grouping):
    n=ord(graph[0])-63
    assert n in (20,22,24) and len(graph)==1+(n*(n-1)//2+5)//6
    a=[0]*n
    for j in range(n):
        for i in range(j):
            pos=j*(j-1)//2+i
            if (ord(graph[1+pos//6])-63)>>(5-pos%6)&1:
                a[i]|=1<<j
                a[j]|=1<<i
    full=(1<<n)-1
    b=42-n
    groups=defaultdict(list)
    limits=defaultdict(int)
    illegal=[]
    for i in range(n):
        key=("degree",i if grouping=="full" else a[i].bit_count())
        groups[key].append((True,1<<i))
        neighbor_degree=23 if n==24 else n
        limits[key]+=b+1-neighbor_degree+a[i].bit_count()
    blue=[full^(x|(1<<i)) for i,x in enumerate(a)]
    for size in (2,3,4):
        for vs in combinations(range(n),size):
            colors={a[i]>>j&1 for i,j in combinations(vs,2)}
            if len(colors)!=1: continue
            red=bool(colors.pop())
            mask=sum(1<<v for v in vs)
            if size==4:
                assert not red
                illegal.append(mask)
                continue
            rows=a if red else blue
            common=full
            for v in vs: common&=rows[v]
            if red:
                cap=min(8,12-common.bit_count()) if size==2 else 3
            else:
                cap=(13 if size==2 else 4)-common.bit_count()
            assert cap>=0
            degrees=tuple(sorted(a[v].bit_count() for v in vs))
            key=("capacity",int(red),size,cap,vs if grouping=="full" else degrees)
            groups[key].append((not red,mask))
            limits[key]+=cap
    keys=list(groups)
    return n,b,[groups[k] for k in keys],[limits[k] for k in keys],sum(k[0]=="degree" for k in keys),illegal,keys


def zeta(a,boolean=False):
    width=1
    while width<len(a):
        view=a.reshape(-1,2*width)
        if boolean: view[:,width:]|=view[:,:width]
        else: view[:,width:]+=view[:,:width]
        width*=2


def solve(graph,grouping,filename):
    n,b,groups,caps,equalities,illegal,keys=setup(graph,grouping)
    size=1<<n
    banned=np.zeros(size,dtype=np.uint8)
    banned[illegal]=1
    zeta(banned,True)
    ids=np.arange(size,dtype=np.uint32)
    bad=banned.astype(bool)
    if n!=24:
        bad|=(np.bitwise_count(ids)<b-14)|(np.bitwise_count(ids)>17)
    weights=[(np.array([m for s,m in g if s],dtype=np.int32),
              np.array([m for s,m in g if not s],dtype=np.int32)) for g in groups]
    def costs(w):
        s=np.zeros(size,dtype=w.dtype)
        x=np.zeros_like(s)
        for val,(sm,xm) in zip(w,weights):
            s[sm]+=val; x[xm]+=val
        zeta(s); zeta(x)
        s+=x[::-1]
        return s
    def columns(masks):
        arr=np.zeros((len(masks),len(groups)+1),dtype=np.float64)
        for i,g in enumerate(groups):
            for use_s,m in g:
                subset=masks if use_s else (size-1)^masks
                arr[:,i]+=(subset&m)==m
        arr[:,-1]=-1
        return arr
    model=highspy.Highs()
    model.setOptionValue("output_flag",False)
    model.setOptionValue("threads",1)
    model.setOptionValue("presolve","off")
    inf=highspy.kHighsInf
    dim=len(groups)+1
    low=np.array([-1.0]*equalities+[0.0]*(len(groups)-equalities)+[-1.e6])
    high=np.array([1.0]*len(groups)+[1.e6])
    model.addVars(dim,low,high)
    model.changeColsCost(dim,np.arange(dim,dtype=np.int32),np.array([-x for x in caps]+[b],dtype=float))
    model.setMaximize()
    seen=set()
    candidate=ids[~bad]
    # Include masks sampled throughout the entire legal interval.
    seeds=candidate[np.linspace(0,len(candidate)-1,num=min(128,len(candidate)),dtype=int)]
    def add(masks):
        new=[int(m) for m in masks if int(m) not in seen]
        if not new: return 0
        seen.update(new)
        matrix=columns(np.asarray(new,dtype=np.uint32))
        ii,jj=np.nonzero(matrix)
        starts=np.searchsorted(ii,np.arange(len(new)+1)).astype(np.int32)
        model.addRows(len(new),np.zeros(len(new)),np.full(len(new),inf),len(jj),starts,
                      jj.astype(np.int32),matrix[ii,jj])
        return len(new)
    add(seeds)
    for it in range(301):
        model.run()
        assert model.getModelStatus()==highspy.HighsModelStatus.kOptimal
        primal=model.getSolution()
        values=np.asarray(primal.col_value)
        objective=model.getObjectiveValue()
        if objective<1.e-7:
            # The dual constraints included so far already prohibit separation.
            # Positive primal column multiplicities are -row_dual or row_dual.
            masks=list(seen)
            print("Feasible feature relaxation",grouping,it,len(seen),flush=True)
            return False
        raw=costs(values[:-1]);raw[bad]=np.inf
        minimum=float(raw.min())
        valid=b*minimum-np.dot(caps,values[:-1])
        if valid>1.e-6:
            for scale in (1000,1000000,1000000000):
                integral=np.rint(values[:-1]*scale).astype(np.int64)
                verify=costs(integral)
                m=int(verify[~bad].min()); margin=b*m-int(np.dot(caps,integral))
                if margin>0:
                    record=dict(graph6=graph,grouping=grouping,rows=[repr(k) for k in keys],
                                weights=integral.tolist(),minimum=m,margin=margin,legal=int((~bad).sum()))
                    Path(filename).write_text(json.dumps(record,indent=2)+"\n")
                    print("Integer certificate",grouping,"iterations",it,"rows",len(keys),"margin",margin,flush=True)
                    return True
        near=np.flatnonzero(raw<values[-1]-1.e-6)
        if len(near)==0: raise ArithmeticError("no separating column at positive model objective")
        # Global lowest costs and additional distinct masks distributed over all violations.
        chosen=np.argpartition(raw, min(48,len(near))-1)[:min(48,len(near))]
        spread=near[np.linspace(0,len(near)-1,num=min(48,len(near)),dtype=int)]
        if not add(np.unique(np.concatenate((chosen,spread)))):
            raise ArithmeticError("repeated separating column")
    print("Open after 300 separation rounds",grouping,len(seen),flush=True)
    return False


if __name__=="__main__":
    source,index,prefix=sys.argv[1:4]
    mode=sys.argv[4] if len(sys.argv)>4 else "grouped"
    record=Path(source).read_text().splitlines()[int(index)-1]
    solve(record,mode,prefix+".json")
