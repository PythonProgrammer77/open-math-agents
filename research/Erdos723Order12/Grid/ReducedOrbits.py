"""Check the disjoint-pair orbit equations after verified pencil deletions for support-30 input 2."""
from OrbitExterior import *
from fractions import Fraction as Q
from math import lcm
from ExteriorMoments import sparse

def data(directory):
    raw=list(map(int,(directory/'rep30-2.txt').read_text().splitlines()[147].split()))
    B=[[j for j in range(30) if b>>j&1] for b in raw[5:]]
    o=json.loads((HERE/'Inputs/support30.json').read_text())['instances'][2]
    cols,rhs,orbs,G,arr=model(o,B)
    allowed=(directory/'support2-cert/147.prune.alive').read_bytes()
    assert len(arr)==len(allowed)
    by={r:i for i,r in enumerate(arr)}
    kept=[]
    for i,(p,m) in enumerate(orbs):
        images={tuple(sorted(g[v] for v in p)) for g in G}
        if all(allowed[by[z]] for z in images):kept.append(i)
    return cols,rhs,orbs,kept
def main(directory):
    from scipy.optimize import linprog,milp,LinearConstraint,Bounds
    from scipy.sparse import hstack
    import numpy as np
    cols,rhs,orbs,keep=data(directory);V=[cols[i] for i in keep]
    A=sparse(V,len(rhs))
    print('remaining orbit sizes',len(keep),sum(orbs[i][1] for i in keep),'pair equations',len(rhs),flush=True)
    f=HERE/'reduced-orbit-147.json'
    if f.exists():s=json.loads(f.read_text())
    else:
        r=linprog(np.ones(2*len(rhs)),A_ub=hstack([-A.T,A.T]),b_ub=[0]*len(V),A_eq=[rhs+[-v for v in rhs]],b_eq=[-1])
        if r.success:
            for bound in (200,1000,10000,1000000):
                v=[Q(float(a-b)).limit_denominator(bound) for a,b in zip(r.x,r.x[len(rhs):])]
                d=lcm(*(x.denominator for x in v));w=[int(d*z) for z in v]
                if sum(a*b for a,b in zip(w,rhs))>=0 or any(sum(w[i]*x for i,x in c.items())<0 for c in V):continue
                s={'dual':w};break
            else:raise ValueError('missing exact ray')
        else:
            r=milp(np.zeros(len(V)),integrality=np.ones(len(V)),bounds=Bounds(0,[orbs[i][1] for i in keep]),constraints=LinearConstraint(A,rhs,rhs),options={'time_limit':60})
            print(r.message,flush=True)
            if r.x is None:return
            s={'counts':[round(x) for x in r.x]}
    if 'dual' in s:
        w=s['dual'];assert sum(a*b for a,b in zip(w,rhs))<0 and all(sum(w[i]*x for i,x in c.items())>=0 for c in V)
        print('exact dual contradicted',sum(a*b for a,b in zip(w,rhs)),flush=True)
    else:
        v=s['counts'];assert len(v)==len(V) and all(0<=n<=orbs[i][1] for i,n in zip(keep,v))
        assert all(sum(c.get(j,0)*n for c,n in zip(V,v))==t for j,t in enumerate(rhs))
        print('exact integer feasible',sum(v),'selected pencils',flush=True)
    f.write_text(json.dumps(s,separators=(',',':'))+'\n')
if __name__=='__main__':main(Path(sys.argv[1]))
