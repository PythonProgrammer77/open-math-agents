"""Vary the complete degree-three ordinary spectrum after eliminating the old all-genera table."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb,gcd,lcm
from pathlib import Path
import json,re,sys
from SquareCuts import populations,ordinary,squares
from MomentMajorant import interpolate,at
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'Overlap'))
import GenusThree as triple
# The aggregate subset-rank witness uses the jointly replayed marked-pencil files.
triple.HERE=HERE.parent/'Overlap/joint-family'
from flint import fmpz_mat


def majorant(form,j,n,rank):
    lo=max(0,j-rank);hi=min(j,n-rank)
    r=[3**i for i in range(lo,lo+3)]
    c=lambda t:form.get((j,t),0)
    p=interpolate(list(zip(r,[c(i) for i in range(lo,lo+3)])))
    v=Q(0)
    for i in range(lo+3,hi+1):
        x=3**i
        v=max(v,(c(i)-at(p,x))/((x-r[0])*(x-r[1])*(x-r[2])))
    pol=[p[0]-v*r[0]*r[1]*r[2],p[1]+v*(r[0]*r[1]+r[1]*r[2]+r[0]*r[2]),p[2]-v*sum(r),v]
    assert all(at(pol,3**i)>=c(i) for i in range(lo,hi+1))
    return pol


def new_cuts(directory):
    cache=directory/'cubic-cuts.json'
    if cache.exists():return json.loads(cache.read_text())
    found=[]
    for side in (0,1):
        rows=ordinary(populations(),side);rank=79-side
        moments=[[sum(v*3**(g*t) for t,v in r.items()) for g in range(4)] for r in rows]
        seen=set()
        for branch in (False,True):
            for j,t,form in squares(rows,rank,plane_weights=branch):
                if t>12:continue
                key=tuple(sorted(form.items()))
                if key in seen:continue
                seen.add(key)
                polys=[majorant(form,z,157,rank) for z in range(j,j+3)]
                value=sum(sum(a*b for a,b in zip(moments[z],p)) for z,p in zip(range(j,j+3),polys))
                if value>=0:continue
                found.append(dict(side=side,j=j,t=t,H=branch,form=[(*k,v) for k,v in key],
                               polys=[list(map(str,p)) for p in polys],old_bound=str(value)))
    cache.write_text(json.dumps(found,separators=(',',':'))+'\n')
    return found


def setup(directory):
    cuts=new_cuts(directory)
    triple.COMMON=triple.FORTY=triple.MARKED=True
    C,D,piv=triple.basis()
    sizes=[max(1,triple.S*comb(157,54+i)*26**(54+i)//(27**157*triple.BASIS)) for i in piv]
    L=fmpz_mat([[comb(157-i,j-i) if i<=j else 0 for i in range(158)] for j in range(158)])
    aff=[(L*fmpz_mat(M)).tolist() for M in (C,D)]
    moments=[]
    for side in (0,1):
        rows=ordinary(populations(),side)
        moments.append([[sum(v*3**(g*t) for t,v in r.items()) for g in range(3)] for r in rows])
    constraints=[]
    for cut in cuts:
        side=cut['side'];j=cut['j']
        a=[Q(0)]*(len(sizes)+1)
        for z,poly in enumerate(cut['polys'],j):
            p=list(map(Q,poly))
            a[0]+=sum(u*v for u,v in zip(p,moments[side][z]))
            a=[t+p[3]*int(c) for t,c in zip(a,aff[side][z])]
        constraints.append(a)
    return C,D,sizes,constraints


def main(directory,old,mode):
    if mode=='baseline':
        triple.main('write-all',str(directory))
        return
    C,D,sizes,cons=setup(directory)
    print('variable degree-three spectrum',len(sizes),'additional proved cuts',len(cons),flush=True)
    if mode=='write':
        src=old.read_text();before,after=src.split('\nBounds\n')
        lines=[]
        for i,a in enumerate(cons):
            terms=[v*s for v,s in zip(a[1:],sizes)];rhs=sum(map(abs,a[1:]),Q(0))/2-a[0]
            if not any(terms):assert rhs<=0;continue
            scale=max(abs(rhs),max(map(abs,terms)),1)
            left=' '.join(('+' if v>0 else '-')+' '+str(abs(v)/scale)+' z'+str(k) for k,v in enumerate(terms) if v)
            lines.append(f' sq{i}: {left} >= {rhs/scale}')
        (directory/'triples-grid.lp').write_text(before+'\n'+'\n'.join(lines)+'\nBounds\n'+after)
    else:
        sol=(directory/'triples-grid.sol').read_text()
        assert sol.startswith('status = OPTIMAL')
        z={int(k):Q(t) for k,t in re.findall(r'^z(\d+) = (\S+)$',sol,re.M)}
        vals=[round(s*z.get(k,Q(0))) for k,s in enumerate(sizes)]
        assert all(a[0]+sum(x*v for x,v in zip(a[1:],vals))>=0 for a in cons)
        spectrum=[int(a[0])+sum(int(v)*x for v,x in zip(a[1:],vals)) for a in C]
        triple.verify(spectrum)
        (HERE/'revised-genus-three.json').write_text(json.dumps(list(map(str,spectrum)),separators=(',',':'))+'\n')
        print('independently evaluated every rounded inequality at the integer spectrum',flush=True)


if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3])
