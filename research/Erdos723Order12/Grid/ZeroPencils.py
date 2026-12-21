"""Universal zero coefficients in the signed exterior partition model of input zero."""
from ExteriorMoments import *
from itertools import chain
def data():
    o=json.loads((HERE/'Inputs/support30.json').read_text())['instances'][0]
    r,y=pattern_system(o); assert r==len(y)
    pts=position_data(o,y)
    ks,b,cols,opts=coordinates(o,y,pts);assert not opts
    types=o['patterns'];enabled={tuple(sorted(t)) for t in profiles(o['multiplicities'],types,8,13)}
    enabled=sorted(t for t in enabled if all(t.count(j)<=y[j] for j in t))
    # Identify exactly which rows went into coordinates(), including its zero-RHS filter.
    idx={tuple(t):i for i,t in enumerate(types)}
    def usable(t):
        cnt=Counter((min(a,z),max(a,z)) for a,z in combinations(t,2))
        return all(k<=b[ks.index(('pair',i,j))] for (i,j),k in cnt.items())
    ts=[t for t in profiles(o['multiplicities'],types,8,13) if all(t.count(j)<=y[j] for j in t) and usable(t)]
    assert len(ts)==len(cols)
    for t,c in zip(ts,cols):
        assert all(c.get(ks.index(('one',i)),0)==t.count(i) for i in range(len(types)))
    return o,ks,b,cols,ts
def discover(cs,b):
    import numpy as np
    from scipy.optimize import linprog
    A=sparse(cs,len(b))
    def primal(s):return linprog([int(j in s)-1 for j in range(len(cs))],A_eq=A,b_eq=b,method='highs')
    seen=set()
    while True:
        r=primal(seen);assert r.success
        new={j for j,x in enumerate(r.x) if x>1e-8}-seen
        if not new:break
        seen|=new
    from scipy.sparse import hstack
    res=linprog(np.ones(2*len(b)),A_ub=hstack([-A.T,A.T]),b_ub=[0 if j in seen else -1 for j in range(len(cs))],
                A_eq=[b+[-t for t in b]],b_eq=[0],method='highs')
    assert res.success
    for lim in (100,1000,10000,1000000):
        v=[Fraction(float(x-y)).limit_denominator(lim) for x,y in zip(res.x,res.x[len(b):])]
        den=lcm(*(q.denominator for q in v));w=[int(q*den) for q in v]
        coeff=[sum(w[j]*a for j,a in c.items()) for c in cs]
        if sum(x*y for x,y in zip(w,b))==0 and min(coeff)>=0 and len(seen)==coeff.count(0):return w
    raise ValueError('rational reconstruction failed')

if __name__=='__main__':
    o,ks,b,c,ts=data();p=HERE/'zero-pencil-certificate.json'
    if '--discover' in sys.argv:
        w=discover(c,b);p.write_text(json.dumps([[ks[i],z] for i,z in enumerate(w) if z],separators=(',',':'))+'\n')
    a={tuple(k):z for k,z in json.loads(p.read_text())};w=[a.get(k,0) for k in ks]
    coeff=[sum(w[i]*v for i,v in col.items()) for col in c]
    assert sum(x*y for x,y in zip(w,b))==0 and min(coeff)>=0
    good=[tuple(sorted(t)) for t,v in zip(ts,coeff) if not v]
    print('allowed exterior pencil types',len(good),'eliminated',sum(v>0 for v in coeff),'dual terms',len(a))
    from flint import fmpq_mat
    V=[col for col,v in zip(c,coeff) if not v]
    M=fmpq_mat([[col.get(i,0) for col in V]+[b0] for i,b0 in enumerate(b)])
    _,r=M.rref();print('rank on surviving face',r,'parameter count',len(V)-r)
    if len(sys.argv)>1 and sys.argv[1]!='--discover':
        out=Path(sys.argv[1])
        start=list(chain.from_iterable([j]*n for j,n in enumerate(o['multiplicities'])))
        with out.open('w') as f:
            print(*start,file=f);print(len(o['patterns']),file=f)
            for t in o['patterns']:print(len(t),*t,file=f)
            print(len(good),file=f)
            for t in good:print(len(t),*t,file=f)
