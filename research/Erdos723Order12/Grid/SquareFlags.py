"""Two-element contraction/deletion squares of one ternary matroid, with integral class bounds."""
from collections import Counter
from math import comb
from pathlib import Path
import json


def spread(pop,total,maximum):
    """Extrema of the sum of binomial coefficients with a capped occupancy."""
    if not pop or not maximum:
        assert total==0
        return 0,0
    assert 0<=total<=pop*maximum
    k,s=divmod(total,pop)
    h,r=divmod(total,maximum)
    return pop*comb(k,2)+s*k,h*comb(maximum,2)+comb(r,2)


def populations():
    src=Path(__file__).resolve().parents[1]/'Overlap/subset-rank-witness.json'
    half=json.loads(src.read_text())
    return half+[[[1-e,t+e+78-j,v] for e,t,v in half[j]] for j in range(78,-1,-1)]


def test(level,rank):
    n=len(level)-1
    limit=n-rank
    flags=[]
    for j,(a,b) in enumerate(zip(level,level[1:])):
        carry=0;row=Counter()
        for t in range(limit+1):
            carry+=(n-j)*a[t]-(j+1)*b[t]
            assert 0<=carry<=(n-j)*a[t]
            row[t]=carry
        assert carry==0
        flags.append(row)
    total=0;problems=[]
    for j in range(n-1):
        m=n-j
        lower={-1:0};upper={-1:0};steps=[]
        for t in range(limit+1):
            pop=level[j][t];codim=rank-j+t
            loops=flags[j][t];non=m*pop-loops
            X=(m-1)*loops;Y=(m-1)*non;Z=(j+1)*flags[j+1][t]
            assert not (Z-X)%2 and not (Y-Z)%2
            # a(t) counts pairs of loops in the contraction at the bottom subset.
            lo,hi=spread(pop,loops,max(0,m-codim))
            hi=min(hi,X//2)
            # d(t) counts pairs of coloops in the top restriction.
            top=level[j+2][t]
            incoming=(j+2)*top-flags[j+1][t-1]
            dlo,dhi=spread(top,incoming,max(0,j+2-t))
            base=(Y-Z)//2
            lower[t-1]=max(lower[t-1],dlo-base)
            upper[t-1]=min(upper[t-1],dhi-base)
            # There are at most (3^codim-1)/2 parallel classes per contraction.
            directions=(3**max(codim,0)-1)//2
            cmin,_=spread(pop*directions,non,m) if pop else (0,0)
            step=(X-Z)//2+cmin
            lower[t]=lo;upper[t]=hi;steps.append(step)
        path={-1:0}
        for t in range(-1,limit+1):
            prev=path[t-1]+steps[t] if t>=0 else 0
            path[t]=max(lower[t],prev)
            if path[t]>upper[t]:
                problems.append((j,t,path[t]-upper[t]));break
        else:
            for t in range(limit+1):
                pop=level[j][t];x=(m-1)*flags[j][t];y=(m-1)*(m*pop-flags[j][t]);z=(j+1)*flags[j+1][t]
                a=path[t];b=x-2*a;c=(z-b)//2-path[t-1];d=(y-z)//2+path[t-1]
                assert min(a,b,c,d)>=0 and a+b+c+d==comb(m,2)*pop
                total+=a+b+c+d
    return total,problems


if __name__=='__main__':
    layers=populations()
    for side in (0,1):
        array=[]
        for row in layers:
            c=Counter()
            for e,t,v in row:c[t+side*e]+=v
            array.append(c)
        total,bad=test(array,79-side)
        print('side',side,'infeasible layers',len(bad),'first',bad[:5],
              'counted squares in feasible layers',total)
