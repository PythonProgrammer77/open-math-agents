"""Check integral infeasibility by explicit branching and bounded-variable rational duals."""
from pathlib import Path
from fractions import Fraction as F
from math import floor,lcm
import argparse,json
from joint_stars import Solver,minimum
from integer_stars import extended

def leaf(bounds,rows,ray):
    load=[0]*len(bounds);need=0
    for idx,y in ray:
        assert type(idx) is int and 0<=idx<len(rows) and type(y) is int
        row=rows[idx];need+=minimum(row,y)
        for j,c in row[2].items():load[j]+=c*y
    cap=sum(a*(hi if a>0 else lo) for a,(lo,hi) in zip(load,bounds))
    assert need>cap

def validate(bounds,rows,tree):
    if tree[0]=='dual':
        leaf(bounds,rows,tree[1]);return 1
    _,j,k,left,right=tree;assert type(j) is int and 0<=j<len(bounds) and type(k) is int
    lo,hi=bounds[j];assert lo<=k<hi
    bounds[j]=(lo,k);p=validate(bounds,rows,left)
    bounds[j]=(k+1,hi);q=validate(bounds,rows,right);bounds[j]=(lo,hi)
    return 1+p+q

def trace(n,r,limit):
    ub,rows=extended(n);rows[-1]=(r,r,rows[-1][2]);bounds=[(0,v) for v in ub]
    H=Solver(ub,rows);h=H.h;hs=H.hs;nodes=0
    nc=sum(x>0 for x in n);eend=nc*(nc+1)//2
    def visit():
        nonlocal nodes
        nodes+=1
        if nodes>limit:raise TimeoutError(nodes)
        h.run();st=h.getModelStatus()
        if st==hs.HighsModelStatus.kInfeasible:
            _,valid,rr=h.getDualRay();assert valid
            q=[(j,F(float(v)).limit_denominator(10000000)) for j,v in enumerate(rr) if abs(v)>1e-8]
            den=lcm(*(y.denominator for _,y in q))
            for s in (1,-1):
                ray=[(j,s*int(v*den)) for j,v in q if v]
                try:leaf(bounds,rows,ray);return ['dual',ray]
                except AssertionError:pass
            raise ValueError('invalid rational ray')
        assert st==hs.HighsModelStatus.kOptimal
        xs=h.getSolution().col_value
        vl=[(int(i<eend or i>=len(ub)-2*nc),abs(v-round(v)), -ub[i],i,v) for i,v in enumerate(xs) if abs(v-round(v))>1e-6]
        if not vl:raise ArithmeticError('integer feasible')
        *_,i,v=max(vl);k=floor(v);lo,hi=bounds[i];assert lo<=k<hi
        bounds[i]=(lo,k);h.changeColBounds(i,lo,k);left=visit()
        bounds[i]=(k+1,hi);h.changeColBounds(i,k+1,hi);right=visit()
        bounds[i]=(lo,hi);h.changeColBounds(i,lo,hi)
        return ['split',i,k,left,right]
    tr=visit();assert validate(bounds,rows,tr)==nodes;return tr,nodes
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',nargs=5,type=int);p.add_argument('r',type=int);p.add_argument('path',type=Path);p.add_argument('--verify',action='store_true');p.add_argument('--nodes',type=int,default=1200);a=p.parse_args();n=tuple(a.n)
    if a.verify:
        ub,rows=extended(n);rows[-1]=(a.r,a.r,rows[-1][2]);tot=validate([(0,v) for v in ub],rows,json.loads(a.path.read_text()))
        print('all',tot,'tree nodes verified')
    else:
        tr,tot=trace(n,a.r,a.nodes);a.path.write_text(json.dumps(tr,separators=(',',':'))+'\n');print('certified nodes',tot)
