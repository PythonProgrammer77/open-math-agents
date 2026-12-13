"""Certified colored triangle deficit bounds from reciprocal heavy-edge incidence."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from math import ceil,lcm
from pathlib import Path
import argparse,json
from check_residues import read,MAX,ceilings

PAIRS=tuple(combinations(range(5),2))
DEGREES=tuple(range(19,24))
PATTERNS=tuple(tuple(choice.count(j) for j in range(5)) for h in range(5) for choice in combinations_with_replacement(range(5),h))

@lru_cache(None)
def cap(i,role):
    d=DEGREES[i];h=sum(role);D=sum(a*b for a,b in zip(DEGREES,role))
    v=min(MAX[i],(9*d+4*h)//2)
    if h==4:
        v=min(v,(11*d+D-112)//2)
        if d==19 and D<86:v=min(v,89)
        if d==20:
            if D<86:v=min(v,95)
            if D<83:v=min(v,94)
    if h<=3:
        if d==19:v=min(v,89)
        if d==20:v=min(v,95)
        if d==22:v=min(v,104)
        if h==3 and not (role[3] or role[4]):
            if d==20:v=min(v,94)
            if d==21:v=min(v,99)
    return v

def columns(n):
    cols=[]
    for i,num in enumerate(n):
        if not num:continue
        for r in PATTERNS:
            if any(u>num2-(i==j) for j,(u,num2) in enumerate(zip(r,n))):continue
            a=[int(i==j) for j in range(5)]
            a.extend(int(i==j)*r[k]-int(i==k)*r[j] for j,k in PAIRS)
            cols.append((i,r,MAX[i]-cap(i,r),tuple(a)))
    return cols

def check(n,proof):
    cs=columns(n);den,Y=proof
    assert type(den) is int and den>0 and len(Y)==15 and all(type(v) is int for v in Y)
    assert all(sum(u*v for u,v in zip(a,Y))<=den*c for _,_,c,a in cs)
    return F(sum(Y[i]*n[i] for i in range(5)),den)

def solve(n):
    import highspy as hs
    import numpy as np
    cs=columns(n);A=np.array([v[3] for v in cs],dtype=np.float64).T;rows,cols=A.shape
    flat=A.ravel();idx=np.flatnonzero(flat);start=np.searchsorted(idx,np.arange(rows+1)*cols).astype(np.int32)
    h=hs.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    h.addVars(cols,np.zeros(cols),np.full(cols,hs.kHighsInf))
    h.changeColsCost(cols,np.arange(cols,dtype=np.int32),np.array([v[2] for v in cs],dtype=np.float64))
    rhs=np.array((*n,*([0]*10)),dtype=np.float64)
    h.addRows(rows,rhs,rhs,len(idx),start,(idx%cols).astype(np.int32),flat[idx])
    h.run();assert h.getModelStatus()==hs.HighsModelStatus.kOptimal
    sol=h.getSolution();Y=[F(x).limit_denominator(100000) for x in sol.row_dual]
    for i in range(5):
        if n[i]:Y[i]=min(c-sum(F(a[j])*Y[j] for j in range(5,15)) for cl,r,c,a in cs if cl==i)
        else:Y[i]=0
    den=lcm(*(F(v).denominator for v in Y));proof=[den,[int(v*den) for v in Y]]
    exact=check(n,proof);assert abs(float(exact)-h.getObjectiveValue())<1e-6
    # The nonzero primal class populations certify the exact optimum of this LP.
    prim=[]
    for col,x in enumerate(sol.col_value):
        if abs(x)>1e-7:
            v=F(x).limit_denominator(100000);prim.append((col,v.numerator,v.denominator))
    check_primal(n,prim,exact)
    return proof,prim

def check_primal(n,prim,obj):
    cs=columns(n);rows=[F(0)]*15;value=0
    for idx,num,den in prim:
        assert all(type(v) is int for v in (idx,num,den)) and 0<=idx<len(cs) and num>0 and den>0
        v=F(num,den);i,r,c,a=cs[idx]
        rows=[p+v*z for p,z in zip(rows,a)];value+=c*v
    assert rows==list(n)+[0]*10 and value==obj

def main():
    p=argparse.ArgumentParser();p.add_argument('frontier');p.add_argument('cert',type=Path);p.add_argument('--verify',action='store_true');p.add_argument('--output',type=Path);a=p.parse_args()
    stored=json.loads(a.cert.read_text()) if a.verify else {};hist=Counter();seen=set();results=[]
    for n in read(a.frontier):
        mins=[]
        for d in (n,n[::-1]):
            key=','.join(map(str,d));seen.add(key)
            if key not in stored:
                assert not a.verify
                proof,prim=solve(d);stored[key]=[proof,prim]
            proof,prim=stored[key];val=check(d,proof);check_primal(d,prim,val);mins.append(ceil(val))
        L=(n[2]-11*(n[0]+n[4]))//2;R=[v for v in range(mins[0],L-mins[1]+1) if (ceilings(n)-v)%3==0 and (ceilings(n[::-1])-L+v)%3==0]
        if R:hist[n[0]+n[4]]+=1
        results.append((*n,*mins,','.join(map(str,R)) or '-'))
    assert seen==set(stored)
    if not a.verify:a.cert.write_text(json.dumps(stored,separators=(',',':'))+'\n')
    if a.output:
        with a.output.open('w') as f:
            print('n19 n20 n21 n22 n23 minimum_red_deficit minimum_blue_deficit colored_red_choices',file=f)
            for record in results:print(*record,file=f)
    print('445 old histograms; colored star LP and residues retain',sum(hist.values()),'by far count',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':main()
