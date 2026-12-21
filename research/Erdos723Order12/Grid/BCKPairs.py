"""Independent rational dual certificates for the exceptional pair in each BCK five-square table."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
from FiveSquares import SETS,residual
import json,sys

HERE=Path(__file__).resolve().parent

def cases():
    for rows in SETS:
        _,cols,holes=residual([rows[0],rows[2]],True)
        assert not holes
        yield sorted(set(map(tuple,cols)))

def discover(cs):
    from scipy.optimize import linprog
    import numpy as np
    A=np.array([[int(k in row) for k in range(48)] for row in cs],dtype=float)
    # Find y with A'y>=0, sum(y)=-1, minimizing its L1 norm.
    r=linprog([1]*(2*len(cs)),A_ub=np.hstack((-A.T,A.T)),b_ub=[0]*48,
              A_eq=[[1]*len(cs)+[-1]*len(cs)],b_eq=[-1],method='highs')
    assert r.success
    y=[Q(float(a-b)).limit_denominator(100000) for a,b in zip(r.x,r.x[len(cs):])]
    den=lcm(*(u.denominator for u in y))
    return [[i,int(u*den)] for i,u in enumerate(y) if u]

def check(cs,cert):
    assert all(0<=i<len(cs) and c for i,c in cert)
    v=[sum(c for i,c in cert if k in cs[i]) for k in range(48)]
    assert min(v)>=0 and sum(c for i,c in cert)<0
    print('certificate terms',len(cert),'right side',sum(c for i,c in cert),'minimum left coefficient',min(v))

if __name__=='__main__':
    file=HERE/'two-square-certificates.json'
    if '--discover' in sys.argv:
        cert=[discover(cs) for cs in cases()]
        for cs,y in zip(cases(),cert):check(cs,y)
        file.write_text(json.dumps(cert,separators=(',',':'))+'\n')
    else:
        for cs,y in zip(cases(),json.loads(file.read_text())):check(cs,y)
    for rows in SETS:
        for i,j in combinations(range(5),2):
            if (i,j)!=(0,2):assert residual([rows[i],rows[j]])[1]>0
    print('All ten constituent pairs excluded in each of the two order-12 tables.')
