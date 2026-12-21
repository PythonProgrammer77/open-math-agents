"""Consecutive Boolean intervals with independent loop counts, including all discrete convexity tangents."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json,re,sys
from MomentLayers import spectra,transform,bounds
from SquareCuts import weight_floor

def add(a,b,scale=1):
    out=Counter(a)
    for k,v in b.items():
        out[k]+=v*scale
        if not out[k]:del out[k]
    return out

def mul(a,v):return {k:x*v for k,x in a.items() if v and x}
def var(k):return {k:1}
def scalar(x):return {None:x} if x else {}

def problem(file,side,degree,first,last,H):
    n=157;r=79-side
    S=spectra(file)
    if side:S=[S[0]]+[transform(A,3**g,78) for g,A in enumerate(S) if g]
    S=S[:degree+1];constraints=[];p={};f={};a={}
    ckind='row' if side else 'kernel';dkind='kernel' if side else 'row'
    d=lambda k,kind:weight_floor(k,kind) if H else k
    def new(j,t):return var(f'p{j}_{t}')
    for j in range(first,last+3):
        ts=bounds(j,r,H);cnt=comb(n,j)
        for t in ts:p[j,t]=new(j,t)
        for g,A in enumerate(S):
            moment=Q(sum(comb(n-v,j-v)*x for v,x in enumerate(A[:j+1])),cnt)
            row=scalar(-moment)
            for t in ts:row=add(row,p[j,t],3**(g*t))
            constraints.append((row,'='))
    for j in range(first,last+2):
        by={}
        for t in range(n-r+1):
            by=add(add(by,p.get((j,t),{})),p.get((j+1,t),{}),-1)
            if (j,t) in p:
                f[j,t]=var(f'f{j}_{t}');constraints.append((add(by,f[j,t],-1),'='))
                constraints.append((add(p[j,t],f[j,t],-1),'>='))
            elif by:constraints.append((by,'='))
    for j in range(first,last+1):
        m=n-j;top=j+2
        for t in range(n-r+1):
            P=p.get((j,t),{});Top=p.get((j+2,t),{})
            F=f.get((j,t),{});G=f.get((j+1,t),{})
            prev=a.get((j,t-1),{})
            A=var(f'a{j}_{t}') if P else {}
            a[j,t]=A
            parallel=add(add(add(G,F,-1),A),prev,-1)
            coloop=add(add(add(P,F,-1),G,-1),prev)
            h=add(Top,f.get((j+1,t-1),{}),-1)
            constraints.append((parallel,'>='));constraints.append((coloop,'>='))
            for size,x,L,B,cap in ((m,A,F,P,m-d(r-j+t,dkind)),(top,coloop,h,Top,top-d(t,ckind))):
                if not B:
                    if x:constraints.append((x,'='))
                    continue
                constraints.append((add(mul(L,max(0,cap-1)),x,-(size-1)),'>='))
                for k in range(1,max(1,cap)):
                    lhs=add(add(mul(x,size*(size-1)),L,-2*k*size),B,k*(k+1))
                    constraints.append((lhs,'>='))
            if not P:continue
            dirs=(3**max(0,r-j+t)-1)//2
            if dirs:
                for k in range(1,m//dirs+1):
                    row=add(add(mul(parallel,m*(m-1)),add(P,F,-1),-2*k*m),P,dirs*k*(k+1))
                    constraints.append((row,'>='))
    return constraints

def write(rows,path):
    s=['Minimize',' obj: 0 p73_0' if not any(any(k and k.startswith('p') for k in row) for row,_ in rows[:1]) else
       ' obj: 0 '+next(k for k in rows[0][0] if k is not None),'Subject To'];seen=set()
    for row,rel in rows:
        v=Q(-row.get(None,0))
        terms=[(k,Q(t)) for k,t in row.items() if k is not None and t]
        if not terms:assert (v==0 if rel=='=' else v<=0);continue
        scale=max([abs(v),1]+[abs(z) for _,z in terms]);rhs=v/scale
        key=(tuple(sorted((k,t/scale) for k,t in terms)),rel,rhs)
        if key in seen:continue
        seen.add(key);text=' '.join(('+' if z>0 else '-')+' '+str(abs(z)/scale)+' '+k for k,z in terms)
        s.append(f' r{len(seen)}: {text} {rel} {rhs}')
    path.write_text('\n'.join(s+['End','']))
    print('exact rows',len(seen),flush=True)
def check(rows,path):
    raw=path.read_text();assert 'status = OPTIMAL' in raw
    values={k:Q(v) for k,v in re.findall(r'^([pfa]\d+_\d+) = (\S+)$',raw,re.M)}
    assert all(v>=0 for v in values.values())
    for row,rel in rows:
        v=row.get(None,0)+sum(c*values.get(k,0) for k,c in row.items() if k is not None)
        assert v==0 if rel=='=' else v>=0
    print('verified feasible rational point',len(values),'nonzero variables',len(rows),'raw rows',flush=True)
if __name__=='__main__':
    mode,path,file,side,deg,first,last,H=sys.argv[1:]
    rows=problem(file,int(side),int(deg),int(first),int(last),int(H))
    (write if mode=='write' else check)(rows,Path(path))
